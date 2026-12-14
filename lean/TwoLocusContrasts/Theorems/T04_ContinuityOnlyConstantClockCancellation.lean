-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix
open MeasureTheory Filter

private lemma hasDerivWithinAt_int_Ici {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ v in (0 : ℝ)..s, f v) (f t) (Set.Ici 0) t := by
  have hInt : IntervalIntegrable f volume 0 t :=
    (hf.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc ht
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hcont0 := hf 0 Set.self_mem_Ici
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨d, hd_pos, hd⟩ := hcont0 (ε / 2) (by linarith)
    refine ⟨d, hd_pos, fun x hx hdist => ?_⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm (Set.mem_singleton_iff.not.mp hx.2))
    have hx_lt : x < d := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
    have hInt_x : IntervalIntegrable f volume 0 x :=
      (hf.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc (le_of_lt hx_pos)
    rw [Real.dist_eq, slope_def_field, sub_zero, intervalIntegral.integral_same, sub_zero]
    have hrew : (∫ v in (0 : ℝ)..x, f v) / x - f 0 = (∫ v in (0 : ℝ)..x, (f v - f 0)) / x := by
      rw [intervalIntegral.integral_sub hInt_x intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      field_simp [ne_of_gt hx_pos]
    rw [hrew, abs_div, abs_of_pos hx_pos]
    have hle : |∫ v in (0 : ℝ)..x, (f v - f 0)| ≤ (ε / 2) * x := by
      refine (intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)).trans ?_
      have hmono : ∫ v in (0 : ℝ)..x, |f v - f 0| ≤ ∫ _ in (0 : ℝ)..x, (ε / 2) := by
        refine intervalIntegral.integral_mono_on (le_of_lt hx_pos)
          (hInt_x.sub intervalIntegrable_const).abs intervalIntegrable_const (fun v hv => ?_)
        have hdv : dist v 0 < d := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact lt_of_le_of_lt hv.2 hx_lt
        have hspec := hd hv.1 hdv
        rw [Real.dist_eq] at hspec; exact le_of_lt hspec
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    have : |∫ v in (0 : ℝ)..x, (f v - f 0)| / x ≤ ε / 2 := (div_le_iff₀ hx_pos).mpr hle
    linarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hmeas : StronglyMeasurableAtFilter f (nhds t) volume :=
      (hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
    have hc : ContinuousAt f t := hf.continuousAt (Ici_mem_nhds ht_pos)
    exact (intervalIntegral.integral_hasDerivAt_right hInt hmeas hc).hasDerivWithinAt

private lemma exp_cancel_and_mean_integral (a m : ℝ → ℝ) (κ δ : ℝ)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hm_cont : ContinuousOn m (Set.Ici 0))
    (hode : SatisfiesMeanODE a (fun _ => κ) (fun _ => δ) m)
    (u : ℝ) (hu : 0 ≤ u) :
    expFactor a (fun _ => δ) 5 0 u / expFactor a (fun _ => δ) 3 0 u =
      Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) ∧
    Real.exp (-(∫ v in (0 : ℝ)..u, (a v + δ))) * m u =
      m 0 - κ * ∫ v in (0 : ℝ)..u, Real.exp (-(∫ s in (0 : ℝ)..v, (a s + δ))) := by
  have hint_a : IntervalIntegrable a volume 0 u :=
    (ha_cont.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc hu
  constructor
  · unfold expFactor
    rw [zero_add, ← Real.exp_sub]
    congr 1
    have h1 : ∫ v in (0 : ℝ)..u, (5 * a v + 2 * δ) =
        5 * (∫ v in (0 : ℝ)..u, a v) + ∫ _ in (0 : ℝ)..u, (2 * δ) := by
      rw [intervalIntegral.integral_add (hint_a.const_mul 5) intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
    have h2 : ∫ v in (0 : ℝ)..u, (3 * a v + 2 * δ) =
        3 * (∫ v in (0 : ℝ)..u, a v) + ∫ _ in (0 : ℝ)..u, (2 * δ) := by
      rw [intervalIntegral.integral_add (hint_a.const_mul 3) intervalIntegrable_const,
        intervalIntegral.integral_const_mul]
    rw [h1, h2]
    ring
  · let E : ℝ → ℝ := fun v => Real.exp (-(∫ s in (0 : ℝ)..v, (a s + δ)))
    have had_cont : ContinuousOn (fun s => a s + δ) (Set.Ici 0) :=
      ha_cont.add continuousOn_const
    have hE_deriv : ∀ v : ℝ, 0 ≤ v → HasDerivWithinAt E (-(a v + δ) * E v) (Set.Ici 0) v := by
      intro v hv
      have hI := hasDerivWithinAt_int_Ici had_cont v hv
      have hexp := hI.neg.exp
      convert hexp using 1
      dsimp [E]; ring
    have hE_cont : ContinuousOn E (Set.Icc 0 u) :=
      fun v hv => (hE_deriv v hv.1).continuousWithinAt.mono (fun w hw => hw.1)
    have hEm_cont : ContinuousOn (fun v => E v * m v) (Set.Icc 0 u) :=
      hE_cont.mul (hm_cont.mono (fun v hv => hv.1))
    have hEm_deriv : ∀ v ∈ Set.Ioo 0 u, HasDerivAt (fun s => E s * m s) (-(κ * E v)) v := by
      intro v hv
      have hEd : HasDerivAt E (-(a v + δ) * E v) v :=
        (hE_deriv v (le_of_lt hv.1)).hasDerivAt (Ici_mem_nhds hv.1)
      have hmd : HasDerivAt m ((a v + δ) * m v - κ) v := hode v (le_of_lt hv.1)
      have hmul := hEd.mul hmd
      convert hmul using 1
      ring
    have hint_kE : IntervalIntegrable (fun v => -(κ * E v)) volume 0 u :=
      ((continuousOn_const.mul hE_cont).neg).intervalIntegrable_of_Icc hu
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu hEm_cont hEm_deriv hint_kE
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hftc
    simp only [E, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul] at hftc
    linarith

private lemma c0_constant_clock_limit (a m F₀ G₀ : ℝ → ℝ) (κ δ C₁ C₂ : ℝ)
    (_hκ : 0 < κ) (_hδ : 0 ≤ δ) (_ha0 : 0 < a 0) (hm0 : 0 < m 0)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (_hm_cont : ContinuousOn m (Set.Ici 0))
    (hF₀_cont : ContinuousOn F₀ (Set.Icc 0 2))
    (hode : SatisfiesMeanODE a (fun _ => κ) (fun _ => δ) m)
    (hG₀ : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |G₀ x - ∫ u in (0 : ℝ)..x, a u * Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) * F₀ (x + u)| ≤
        C₁ * x ^ 3)
    (hF₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |F₀ (2 * u) - expFactor a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2)| ≤ C₂ * u ^ 2) :
    let A₀ : ℝ := a 0 * (m 0) ^ 2 / 2
    Filter.Tendsto
      (fun x => (G₀ x - (2 / (m 0) ^ 2) * ∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) / x ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((A₀ ^ 2 / (m 0) ^ 2) * (2 * κ / m 0 - a 0))) := by
  intro A₀
  have hF0_eq : F₀ 0 = A₀ := by
    have h0 := hF₀ 0 ⟨le_rfl, zero_le_one⟩
    simp only [mul_zero, expFactor, zero_add, intervalIntegral.integral_same, neg_zero,
      Real.exp_zero, one_mul, zero_pow (by norm_num : 2 ≠ 0)] at h0
    have hzero : |F₀ 0 - A₀| = 0 := le_antisymm h0 (abs_nonneg _)
    linarith [abs_eq_zero.mp hzero]
  -- Define smooth auxiliary functions E_a(u) = exp(-∫_0^u a), M(u) = exp(-∫_0^u (a+δ)) * m(u), Q(u) = E_a(u) / M(u)^2
  let Ea : ℝ → ℝ := fun u => Real.exp (-(∫ v in (0 : ℝ)..u, a v))
  let Ead : ℝ → ℝ := fun u => Real.exp (-(∫ v in (0 : ℝ)..u, (a v + δ)))
  let M : ℝ → ℝ := fun u => Ead u * m u
  let Q : ℝ → ℝ := fun u => Ea u / (M u) ^ 2
  have hEa_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt Ea (-(a u) * Ea u) (Set.Ici 0) u := by
    intro u hu
    have h := (hasDerivWithinAt_int_Ici ha_cont u hu).neg.exp
    convert h using 1; dsimp [Ea]; ring
  have had_cont : ContinuousOn (fun s => a s + δ) (Set.Ici 0) :=
    ha_cont.add continuousOn_const
  have hEad_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt Ead (-(a u + δ) * Ead u) (Set.Ici 0) u := by
    intro u hu
    have h := (hasDerivWithinAt_int_Ici had_cont u hu).neg.exp
    convert h using 1; dsimp [Ead]; ring
  have hM_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt M (-(κ * Ead u)) (Set.Ici 0) u := by
    intro u hu
    have hmul := (hEad_deriv u hu).mul ((hode u hu).hasDerivWithinAt (s := Set.Ici 0))
    convert hmul using 1; dsimp [M]; ring
  have hEa0 : Ea 0 = 1 := by simp [Ea]
  have hEad0 : Ead 0 = 1 := by simp [Ead]
  have hM0 : M 0 = m 0 := by simp [M, Ead]
  have hQ0 : Q 0 = 1 / (m 0) ^ 2 := by simp [Q, Ea, M, Ead]
  have hQ_deriv0 : HasDerivWithinAt Q ((1 / (m 0) ^ 2) * (2 * κ / m 0 - a 0)) (Set.Ici 0) 0 := by
    have hEa0_d : HasDerivWithinAt Ea (-a 0) (Set.Ici 0) 0 := by
      simpa [hEa0] using hEa_deriv 0 le_rfl
    have hM0_d : HasDerivWithinAt M (-κ) (Set.Ici 0) 0 := by
      simpa [hEad0] using hM_deriv 0 le_rfl
    have hM2_d : HasDerivWithinAt (fun u => (M u) ^ 2) (2 * m 0 * (-κ)) (Set.Ici 0) 0 := by
      have hp := hM0_d.pow 2
      convert hp using 1; rw [hM0]; ring
    have hdiv := hEa0_d.div hM2_d (by rw [hM0]; exact pow_ne_zero 2 (ne_of_gt hm0))
    convert hdiv using 1
    rw [hEa0, hM0]
    field_simp [ne_of_gt hm0]
    ring
  -- Exact algebraic identity: for u ≥ 0, a u * exp(-2 ∫_0^u a) = 2 * Q u * (expFactor a δ 3 0 u * (a u * m u ^ 2 / 2))
  have halg : ∀ u : ℝ, 0 ≤ u → m u ≠ 0 →
      a u * Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) =
        2 * Q u * (expFactor a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2)) := by
    intro u hu hmu_ne
    have hint_a : IntervalIntegrable a volume 0 u :=
      (ha_cont.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc hu
    have hIad : ∫ v in (0 : ℝ)..u, (a v + δ) = (∫ v in (0 : ℝ)..u, a v) + δ * u := by
      rw [intervalIntegral.integral_add hint_a intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hI3 : ∫ v in (0 : ℝ)..u, (3 * a v + 2 * δ) = 3 * (∫ v in (0 : ℝ)..u, a v) + 2 * δ * u := by
      rw [intervalIntegral.integral_add (hint_a.const_mul 3) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hEad_ne : Ead u ≠ 0 := Real.exp_ne_zero _
    have hM_ne : M u ≠ 0 := mul_ne_zero hEad_ne hmu_ne
    dsimp [Q, Ea, M, Ead, expFactor]
    rw [zero_add, hIad, hI3]
    have hpow_exp : (Real.exp (-((∫ v in (0 : ℝ)..u, a v) + δ * u))) ^ 2 =
        Real.exp (-(2 * (∫ v in (0 : ℝ)..u, a v) + 2 * δ * u)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [mul_pow, hpow_exp]
    have hexp_ne : Real.exp (-(2 * (∫ v in (0 : ℝ)..u, a v) + 2 * δ * u)) ≠ 0 := Real.exp_ne_zero _
    field_simp [hexp_ne, hmu_ne]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  -- Bound on M away from 0 on [0, r_m] for some r_m ∈ (0, 1]
  have hM_cont0 : ContinuousWithinAt M (Set.Ici 0) 0 := (hM_deriv 0 le_rfl).continuousWithinAt
  rw [Metric.continuousWithinAt_iff] at hM_cont0
  obtain ⟨rm, hrm_pos, hrm_bnd⟩ := hM_cont0 (m 0 / 2) (by linarith)
  set r₀ : ℝ := min (rm / 2) 1
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) one_pos
  have hr₀_le1 : r₀ ≤ 1 := min_le_right _ _
  have hM_pos_on : ∀ u ∈ Set.Icc 0 r₀, m 0 / 2 ≤ M u := by
    intro u hu
    have hdist : dist u 0 < rm := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact lt_of_le_of_lt hu.2 (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hspec := hrm_bnd hu.1 hdist
    rw [Real.dist_eq, hM0, abs_lt] at hspec
    linarith
  have hm_ne_on : ∀ u ∈ Set.Icc 0 r₀, m u ≠ 0 := by
    intro u hu hzero
    have h1 := hM_pos_on u hu
    have h2 : M u = 0 := by simp [M, hzero]
    linarith
  -- Uniform bounds on |F₀| on [0, 2] and |Q| on [0, r₀]
  obtain ⟨yF, _, hyF⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 2))
    hF₀_cont.abs
  set BF : ℝ := |F₀ yF| + 1
  have hBF_pos : 0 < BF := by positivity
  have hF₀_ub : ∀ y ∈ Set.Icc (0 : ℝ) 2, |F₀ y| ≤ BF := fun y hy => (hyF hy).trans (by linarith)
  have hEa_cont : ContinuousOn Ea (Set.Icc 0 r₀) :=
    fun u hu => (hEa_deriv u hu.1).continuousWithinAt.mono (fun v hv => hv.1)
  have hM_cont : ContinuousOn M (Set.Icc 0 r₀) :=
    fun u hu => (hM_deriv u hu.1).continuousWithinAt.mono (fun v hv => hv.1)
  have hQ_cont : ContinuousOn Q (Set.Icc 0 r₀) :=
    hEa_cont.div (hM_cont.pow 2) (fun u hu => pow_ne_zero 2 (by linarith [hM_pos_on u hu]))
  obtain ⟨yQ, _, hyQ⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hr₀_pos))
    hQ_cont.abs
  set BQ : ℝ := |Q yQ| + 1
  have hBQ_pos : 0 < BQ := by positivity
  have hQ_ub : ∀ u ∈ Set.Icc 0 r₀, |Q u| ≤ BQ := fun u hu => (hyQ hu).trans (by linarith)
  -- Target limit value
  set Q' : ℝ := (1 / (m 0) ^ 2) * (2 * κ / m 0 - a 0)
  have htarget : (A₀ ^ 2 / (m 0) ^ 2) * (2 * κ / m 0 - a 0) = Q' * A₀ ^ 2 := by
    dsimp [Q']; ring
  rw [htarget, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Get δ₁ from Q'(0) = Q' so |Q u - Q 0 - Q' * u| ≤ ε₁ * u on (0, δ₁)
  set ε₁ : ℝ := ε / (6 * BF ^ 2)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hQ_slope := hasDerivWithinAt_iff_tendsto_slope.mp hQ_deriv0
  rw [Metric.tendsto_nhdsWithin_nhds] at hQ_slope
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hQ_slope ε₁ hε₁_pos
  -- Get δ₂ from continuity of F₀ at 0 so |F₀ y - A₀| ≤ ε₂ on [0, 2 δ₂]
  set ε₂ : ℝ := ε / (6 * (|Q'| + 1) * (2 * BF))
  have hε₂_pos : 0 < ε₂ := by positivity
  have hF_cont0 : ContinuousWithinAt F₀ (Set.Icc 0 2) 0 := hF₀_cont 0 ⟨le_rfl, by norm_num⟩
  rw [Metric.continuousWithinAt_iff] at hF_cont0
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hF_cont0 ε₂ hε₂_pos
  -- Choose δ₃ so (|C₁| + 2 * BQ * |C₂| * BF) * x < ε / 3
  set Krem : ℝ := |C₁| + 2 * BQ * |C₂| * BF + 1
  have hKrem_pos : 0 < Krem := by positivity
  set δ₃ : ℝ := ε / (3 * Krem)
  have hδ₃_pos : 0 < δ₃ := by positivity
  set δ_fin : ℝ := min (min r₀ δ₁) (min (δ₂ / 2) δ₃)
  have hδ_fin_pos : 0 < δ_fin := lt_min (lt_min hr₀_pos hδ₁_pos) (lt_min (by linarith) hδ₃_pos)
  refine ⟨δ_fin, hδ_fin_pos, fun x hx hdist => ?_⟩
  have hx_pos : 0 < x := Set.mem_Ioi.mp hx
  have hx_lt : x < δ_fin := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
  have hx_r₀ : x ≤ r₀ := le_of_lt (lt_of_lt_of_le hx_lt (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hx_1 : x < 1 := lt_of_lt_of_le (lt_of_lt_of_le hx_lt (le_trans (min_le_left _ _) (min_le_left _ _))) hr₀_le1
  have hx_δ₁ : x < δ₁ := lt_of_lt_of_le hx_lt (le_trans (min_le_left _ _) (min_le_right _ _))
  have hx_δ₂ : 2 * x < δ₂ := by
    have : x < δ₂ / 2 := lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    linarith
  have hx_δ₃ : x < δ₃ := lt_of_lt_of_le hx_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Exact decomposition of numerator:
  -- G₀ x - (2 / m₀^2) ∫_0^x F₀(2u) F₀(x+u) du
  --   = [G₀ x - ∫_0^x a(u) exp(-2 ∫_0^u a) F₀(x+u) du]
  --   + ∫_0^x [a(u) exp(-2 ∫_0^u a) - 2 Q(u) F₀(2u)] F₀(x+u) du
  --   + ∫_0^x 2 (Q(u) - Q(0) - Q' * u) F₀(2u) F₀(x+u) du
  --   + ∫_0^x 2 Q' u (F₀(2u) F₀(x+u) - A₀^2) du
  --   + Q' A₀^2 x^2
  let k_a : ℝ → ℝ := fun u => a u * Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v))
  have hka_cont : ContinuousOn k_a (Set.Icc 0 x) := by
    have h1 : ContinuousOn a (Set.Icc 0 x) := ha_cont.mono (fun u hu => hu.1)
    have h2 : ContinuousOn (fun u => Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v))) (Set.Icc 0 x) := by
      have hEa_c : ContinuousOn Ea (Set.Icc 0 x) := hEa_cont.mono (Set.Icc_subset_Icc_right hx_r₀)
      have heq : (fun u => Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v))) = (fun u => (Ea u) ^ 2) := by
        ext u; dsimp [Ea]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [heq]; exact hEa_c.pow 2
    exact h1.mul h2
  have hF2u_cont : ContinuousOn (fun u => F₀ (2 * u)) (Set.Icc 0 x) :=
    hF₀_cont.comp (continuousOn_const.mul continuousOn_id)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩)
  have hFxu_cont : ContinuousOn (fun u => F₀ (x + u)) (Set.Icc 0 x) :=
    hF₀_cont.comp (continuousOn_const.add continuousOn_id)
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩)
  have hQ_cx : ContinuousOn Q (Set.Icc 0 x) := hQ_cont.mono (Set.Icc_subset_Icc_right hx_r₀)
  have hint_kaF : IntervalIntegrable (fun u => k_a u * F₀ (x + u)) volume 0 x :=
    (hka_cont.mul hFxu_cont).intervalIntegrable_of_Icc (le_of_lt hx_pos)
  have hint_FF : IntervalIntegrable (fun u => F₀ (2 * u) * F₀ (x + u)) volume 0 x :=
    (hF2u_cont.mul hFxu_cont).intervalIntegrable_of_Icc (le_of_lt hx_pos)
  have hint_t2 : IntervalIntegrable (fun u => (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) volume 0 x :=
    ((hka_cont.sub ((continuousOn_const.mul hQ_cx).mul hF2u_cont)).mul hFxu_cont).intervalIntegrable_of_Icc
      (le_of_lt hx_pos)
  have hint_t3 : IntervalIntegrable (fun u => 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) volume 0 x :=
    ((continuousOn_const.mul ((hQ_cx.sub continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id))).mul (hF2u_cont.mul hFxu_cont)).intervalIntegrable_of_Icc
      (le_of_lt hx_pos)
  have hint_t4 : IntervalIntegrable (fun u => 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)) volume 0 x :=
    (((continuousOn_const.mul continuousOn_id).mul
      ((hF2u_cont.mul hFxu_cont).sub continuousOn_const))).intervalIntegrable_of_Icc (le_of_lt hx_pos)
  have hint_t5 : IntervalIntegrable (fun u => 2 * Q' * A₀ ^ 2 * u) volume 0 x :=
    (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have ht5_val : ∫ u in (0 : ℝ)..x, 2 * Q' * A₀ ^ 2 * u = Q' * A₀ ^ 2 * x ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hsum_int :
      (∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)) - (2 / (m 0) ^ 2) * (∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) -
        Q' * A₀ ^ 2 * x ^ 2 =
      (∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
      (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
      (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)) := by
    rw [← ht5_val, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_kaF (hint_FF.const_mul _),
      ← intervalIntegral.integral_sub (hint_kaF.sub (hint_FF.const_mul _)) hint_t5,
      ← intervalIntegral.integral_add hint_t2 hint_t3,
      ← intervalIntegral.integral_add (hint_t2.add hint_t3) hint_t4]
    refine intervalIntegral.integral_congr (fun u _ => ?_)
    rw [hQ0]; ring
  -- Bound each of the 4 error pieces
  have hE1 : |G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)| ≤ |C₁| * x ^ 3 := by
    have h := hG₀ x ⟨hx_pos, hx_1⟩
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
  have hE2 : |∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)| ≤
      2 * BQ * |C₂| * BF * x ^ 3 := by
    have h1 : |∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)| ≤
        ∫ u in (0 : ℝ)..x, |(k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)
    refine h1.trans ?_
    have hmono : ∫ u in (0 : ℝ)..x, |(k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)| ≤
        ∫ _ in (0 : ℝ)..x, (2 * BQ * |C₂| * BF * x ^ 2) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hx_pos) hint_t2.abs intervalIntegrable_const
        (fun u hu => ?_)
      have hu_r₀ : u ∈ Set.Icc 0 r₀ := ⟨hu.1, le_trans hu.2 hx_r₀⟩
      have hu_1 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, le_trans hu.2 (le_of_lt hx_1)⟩
      have hxu_2 : x + u ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩
      have ha_eq := halg u hu.1 (hm_ne_on u hu_r₀)
      have hdiff_eq : k_a u - 2 * Q u * F₀ (2 * u) =
          -(2 * Q u * (F₀ (2 * u) - expFactor a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2))) := by
        dsimp [k_a]; linarith
      rw [hdiff_eq, abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hQ_u := hQ_ub u hu_r₀
      have hF_err := (hF₀ u hu_1).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (sq_nonneg u))
      have hu2_le : u ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.2
      have hF_u := hF₀_ub (x + u) hxu_2
      have hstep1 : 2 * |Q u| * |F₀ (2 * u) - expFactor a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2)| ≤
          2 * BQ * (|C₂| * x ^ 2) := by
        have h1' : |C₂| * u ^ 2 ≤ |C₂| * x ^ 2 := mul_le_mul_of_nonneg_left hu2_le (abs_nonneg C₂)
        have h2' : 2 * |Q u| ≤ 2 * BQ := by linarith
        exact mul_le_mul h2' (hF_err.trans h1') (abs_nonneg _) (by positivity)
      have hstep2 := mul_le_mul hstep1 hF_u (abs_nonneg _) (by positivity)
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith
  have hE3 : |∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))| ≤
      (ε / 6) * x ^ 2 := by
    have h1 : |∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))| ≤
        ∫ u in (0 : ℝ)..x, |2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)
    refine h1.trans ?_
    have hmono : ∫ u in (0 : ℝ)..x, |2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))| ≤
        ∫ u in (0 : ℝ)..x, (2 * ε₁ * BF ^ 2 * u) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hx_pos) hint_t3.abs
        (Continuous.intervalIntegrable (by fun_prop) 0 x) (fun u hu => ?_)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
      have hF2 : |F₀ (2 * u)| ≤ BF := hF₀_ub (2 * u) ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩
      have hFx : |F₀ (x + u)| ≤ BF := hF₀_ub (x + u) ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩
      have hQerr : |Q u - Q 0 - Q' * u| ≤ ε₁ * u := by
        by_cases hu0 : u = 0
        · subst hu0; simp
        · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          have hmem : u ∈ Set.Ici (0 : ℝ) \ {0} := ⟨hu.1, hu0⟩
          have hdu : dist u 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]; exact lt_of_le_of_lt hu.2 hx_δ₁
          have hsb := hδ₁ hmem hdu
          rw [Real.dist_eq, slope_def_field, sub_zero] at hsb
          have hdiv : |Q u - Q 0 - Q' * u| / u = |(Q u - Q 0) / u - Q'| := by
            have hd := (abs_div (Q u - Q 0 - Q' * u) u).symm
            rw [abs_of_pos hu_pos] at hd
            rw [hd]; congr 1; field_simp [ne_of_gt hu_pos]
          rw [← div_le_iff₀ hu_pos, hdiv]
          exact le_of_lt hsb
      have hmul1 : |F₀ (2 * u)| * |F₀ (x + u)| ≤ BF ^ 2 := by
        rw [sq]; exact mul_le_mul hF2 hFx (abs_nonneg _) (le_of_lt hBF_pos)
      have hmul2 : 2 * |Q u - Q 0 - Q' * u| * (|F₀ (2 * u)| * |F₀ (x + u)|) ≤
          (2 * (ε₁ * u)) * BF ^ 2 :=
        mul_le_mul (by linarith) hmul1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hε₁_pos) hu.1))
      linarith
    rw [intervalIntegral.integral_const_mul, integral_id] at hmono
    have hcalc : 2 * ε₁ * BF ^ 2 * ((x ^ 2 - 0 ^ 2) / 2) = (ε / 6) * x ^ 2 := by
      dsimp [ε₁]; field_simp [ne_of_gt hBF_pos]; ring
    linarith
  have hE4 : |∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)| ≤
      (ε / 6) * x ^ 2 := by
    have h1 : |∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)| ≤
        ∫ u in (0 : ℝ)..x, |2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)
    refine h1.trans ?_
    have hmono : ∫ u in (0 : ℝ)..x, |2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)| ≤
        ∫ u in (0 : ℝ)..x, (2 * (|Q'| + 1) * (2 * BF * ε₂) * u) := by
      refine intervalIntegral.integral_mono_on (le_of_lt hx_pos) hint_t4.abs
        (Continuous.intervalIntegrable (by fun_prop) 0 x) (fun u hu => ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hu.1]
      have h2u_mem : 2 * u ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩
      have hxu_mem : x + u ∈ Set.Icc (0 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2, hx_1]⟩
      have h2u_close : |F₀ (2 * u) - A₀| ≤ ε₂ := by
        have hd : dist (2 * u) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
        have hs := hδ₂ h2u_mem hd
        rw [Real.dist_eq, hF0_eq] at hs; exact le_of_lt hs
      have hxu_close : |F₀ (x + u) - A₀| ≤ ε₂ := by
        have hd : dist (x + u) 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
        have hs := hδ₂ hxu_mem hd
        rw [Real.dist_eq, hF0_eq] at hs; exact le_of_lt hs
      have hprod_diff : |F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2| ≤ 2 * BF * ε₂ := by
        have hrew : F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2 =
            (F₀ (2 * u) - A₀) * F₀ (x + u) + A₀ * (F₀ (x + u) - A₀) := by ring
        rw [hrew]
        have htri := abs_add_le ((F₀ (2 * u) - A₀) * F₀ (x + u)) (A₀ * (F₀ (x + u) - A₀))
        rw [abs_mul, abs_mul] at htri
        have hA0_ub : |A₀| ≤ BF := by rw [← hF0_eq]; exact hF₀_ub 0 ⟨le_rfl, by norm_num⟩
        have hFx_ub : |F₀ (x + u)| ≤ BF := hF₀_ub (x + u) hxu_mem
        have hm1 : |F₀ (2 * u) - A₀| * |F₀ (x + u)| ≤ ε₂ * BF :=
          mul_le_mul h2u_close hFx_ub (abs_nonneg _) (le_of_lt hε₂_pos)
        have hm2 : |A₀| * |F₀ (x + u) - A₀| ≤ BF * ε₂ :=
          mul_le_mul hA0_ub hxu_close (abs_nonneg _) (le_of_lt hBF_pos)
        linarith
      have hq_le : 2 * |Q'| * u ≤ 2 * (|Q'| + 1) * u :=
        mul_le_mul_of_nonneg_right (by linarith) hu.1
      have hmul := mul_le_mul hq_le hprod_diff (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hu.1)
      have hring : 2 * (|Q'| + 1) * u * (2 * BF * ε₂) = 2 * (|Q'| + 1) * (2 * BF * ε₂) * u := by ring
      exact hmul.trans_eq hring
    rw [intervalIntegral.integral_const_mul, integral_id] at hmono
    have hcalc : 2 * (|Q'| + 1) * (2 * BF * ε₂) * ((x ^ 2 - 0 ^ 2) / 2) = (ε / 6) * x ^ 2 := by
      dsimp [ε₂]
      have hne1 : |Q'| + 1 ≠ 0 := ne_of_gt (by positivity)
      have hne2 : 2 * BF ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne1, hne2]; ring
    linarith
  -- Combine all 4 bounds and divide by x^2
  rw [Real.dist_eq]
  have hquot : (G₀ x - (2 / (m 0) ^ 2) * ∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) / x ^ 2 -
      Q' * A₀ ^ 2 =
      ((G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)) +
        ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
         (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
         (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)))) / x ^ 2 := by
    rw [← hsum_int]
    field_simp [ne_of_gt hx_pos]
    ring
  rw [hquot, abs_div, abs_of_pos (by positivity : 0 < x ^ 2)]
  have hnum_le : |(G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)) +
      ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
       (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
       (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)))| ≤
      Krem * x ^ 3 + (ε / 3) * x ^ 2 := by
    have h1 := abs_add_le (G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u))
      ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
       (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
       (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)))
    have h2 := abs_add_le
      ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
       (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))))
      (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2))
    have h3 := abs_add_le
      (∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u))
      (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u)))
    have hnum_comb :
        |(G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)) +
          ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
           (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
           (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)))| ≤
        |C₁| * x ^ 3 + (2 * BQ * |C₂| * BF * x ^ 3 + ((ε / 6) * x ^ 2 + (ε / 6) * x ^ 2)) :=
      h1.trans (add_le_add hE1 (h2.trans (add_le_add (h3.trans (add_le_add hE2 hE3)) hE4))) |> fun hm => by
        linarith only [hm]
    have hK_le : |C₁| * x ^ 3 + 2 * BQ * |C₂| * BF * x ^ 3 ≤ Krem * x ^ 3 := by
      have hcoef : |C₁| + 2 * BQ * |C₂| * BF ≤ Krem := by dsimp [Krem]; linarith
      have hx3_nn : 0 ≤ x ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_right hcoef hx3_nn
      linarith only [hm]
    linarith only [hnum_comb, hK_le]
  have hdiv : (Krem * x ^ 3 + (ε / 3) * x ^ 2) / x ^ 2 = Krem * x + ε / 3 := by
    field_simp [ne_of_gt hx_pos]
  have hKx : Krem * x < ε / 3 := by
    have h1 : Krem * x < Krem * δ₃ := mul_lt_mul_of_pos_left hx_δ₃ hKrem_pos
    have h2 : Krem * δ₃ = ε / 3 := by dsimp [δ₃]; field_simp [ne_of_gt hKrem_pos]
    linarith
  calc |(G₀ x - ∫ u in (0 : ℝ)..x, k_a u * F₀ (x + u)) +
        ((∫ u in (0 : ℝ)..x, (k_a u - 2 * Q u * F₀ (2 * u)) * F₀ (x + u)) +
         (∫ u in (0 : ℝ)..x, 2 * (Q u - Q 0 - Q' * u) * (F₀ (2 * u) * F₀ (x + u))) +
         (∫ u in (0 : ℝ)..x, 2 * Q' * u * (F₀ (2 * u) * F₀ (x + u) - A₀ ^ 2)))| / x ^ 2
      ≤ (Krem * x ^ 3 + (ε / 3) * x ^ 2) / x ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
    _ = Krem * x + ε / 3 := hdiv
    _ < ε := by linarith

/-- Target 04 (§3.2, Theorem 1.2 part 2): Continuity-only (`C⁰`) recovery of an unknown
constant mutation clock `κ > 0` via exact `2 δ` cancellation and the derivative-free
integral limit Eq. (3.7), plus exact verification at the constant benchmark `a = κ = 1, δ = 0`. -/
theorem t04_continuity_only_constant_clock_cancellation :
    (∀ (a m : ℝ → ℝ) (κ δ : ℝ),
      ContinuousOn a (Set.Ici 0) → ContinuousOn m (Set.Ici 0) →
      SatisfiesMeanODE a (fun _ => κ) (fun _ => δ) m →
      ∀ u : ℝ, 0 ≤ u →
        expFactor a (fun _ => δ) 5 0 u / expFactor a (fun _ => δ) 3 0 u =
          Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) ∧
        Real.exp (-(∫ v in (0 : ℝ)..u, (a v + δ))) * m u =
          m 0 - κ * ∫ v in (0 : ℝ)..u, Real.exp (-(∫ s in (0 : ℝ)..v, (a s + δ)))) ∧
    (∀ (a m F₀ G₀ : ℝ → ℝ) (κ δ C₁ C₂ : ℝ),
      0 < κ → 0 ≤ δ → 0 < a 0 → 0 < m 0 →
      ContinuousOn a (Set.Ici 0) → ContinuousOn m (Set.Ici 0) →
      ContinuousOn F₀ (Set.Icc 0 2) →
      SatisfiesMeanODE a (fun _ => κ) (fun _ => δ) m →
      (∀ x ∈ Set.Ioo (0 : ℝ) 1,
        |G₀ x - ∫ u in (0 : ℝ)..x, a u * Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) * F₀ (x + u)| ≤
          C₁ * x ^ 3) →
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        |F₀ (2 * u) - expFactor a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2)| ≤ C₂ * u ^ 2) →
      let A₀ : ℝ := a 0 * (m 0) ^ 2 / 2
      Filter.Tendsto
        (fun x => (G₀ x - (2 / (m 0) ^ 2) * ∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) / x ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((A₀ ^ 2 / (m 0) ^ 2) * (2 * κ / m 0 - a 0)))) ∧
    (∀ (a₀ m₀ κ₁ κ₂ : ℝ), 0 < a₀ → 0 < m₀ →
      let A₀ : ℝ := a₀ * m₀ ^ 2 / 2
      (A₀ ^ 2 / m₀ ^ 2) * (2 * κ₁ / m₀ - a₀) = (A₀ ^ 2 / m₀ ^ 2) * (2 * κ₂ / m₀ - a₀) →
      κ₁ = κ₂) ∧
    (let F₀ : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.exp (-(3 * x / 2))
     let G₀ : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, Real.exp (-(2 * u)) * F₀ (x + u)
     Filter.Tendsto
       (fun x => (G₀ x - 2 * ∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) / x ^ 2)
       (nhdsWithin 0 (Set.Ioi 0))
       (nhds (1 / 4 : ℝ))) := by
  refine ⟨exp_cancel_and_mean_integral, c0_constant_clock_limit, ?_, ?_⟩
  · intro a₀ m₀ κ₁ κ₂ ha₀ hm₀ A₀ heq
    have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
    have hfac_ne : A₀ ^ 2 / m₀ ^ 2 ≠ 0 := by positivity
    have h1 := mul_left_cancel₀ hfac_ne heq
    have h2 : 2 * κ₁ / m₀ = 2 * κ₂ / m₀ := by linarith
    have h3 : 2 * κ₁ = 2 * κ₂ := by
      have := congr_arg (· * m₀) h2
      simpa [div_mul_cancel₀ _ (ne_of_gt hm₀)] using this
    linarith
  · intro F₀ G₀
    have h := c0_constant_clock_limit (fun _ => 1) (fun _ => 1) F₀ G₀ 1 0 0 0
      one_pos le_rfl one_pos one_pos
      continuousOn_const continuousOn_const (Continuous.continuousOn (by fun_prop))
      (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
      (fun x _ => by
        have heq : (∫ u in (0 : ℝ)..x, (1 : ℝ) * Real.exp (-(2 * ∫ _ in (0 : ℝ)..u, (1 : ℝ))) * F₀ (x + u)) =
            G₀ x := by
          dsimp [G₀]; refine intervalIntegral.integral_congr (fun u _ => by simp)
        rw [heq, sub_self, abs_zero]; simp)
      (fun u _ => by
        have heq : expFactor (fun _ => 1) (fun _ => 0) 3 0 u * ((1 : ℝ) * (1 : ℝ) ^ 2 / 2) = F₀ (2 * u) := by
          dsimp [expFactor, F₀]
          simp only [zero_add, mul_one, mul_zero, add_zero, intervalIntegral.integral_const,
            smul_eq_mul, sub_zero, one_pow]
          ring_nf
        rw [heq, sub_self, abs_zero]; simp)
    dsimp only at h
    have hlim_eq : ((1 * 1 ^ 2 / 2 : ℝ) ^ 2 / 1 ^ 2) * (2 * 1 / 1 - 1) = (1 / 4 : ℝ) := by norm_num
    rw [hlim_eq] at h
    exact h.congr (fun x => by simp [F₀, G₀])

end TwoLocusContrasts
