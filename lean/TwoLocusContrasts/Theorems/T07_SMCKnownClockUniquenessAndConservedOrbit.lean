-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private lemma smc_laplace_density_identity (a m V : ℝ → ℝ) (amin amax δ r B : ℝ)
    (hδ : 0 ≤ δ) (hr : 0 ≤ r)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hm_cont : ContinuousOn m (Set.Ici 0))
    (hV_cont : ContinuousOn V (Set.Ici 0))
    (ha_bd : IsBoundedPos a amin amax)
    (hB : ∀ t : ℝ, 0 ≤ t → |m t| ≤ B ∧ |V t| ≤ B)
    (hV_ode : ∀ t : ℝ, 0 ≤ t → HasDerivAt V ((a t + 2 * r + 2 * δ) * V t - a t * (m t) ^ 2) t) :
    V 0 = ∫ s in Set.Ioi (0 : ℝ),
      Real.exp (-(2 * r * s)) *
        (Real.exp (-(∫ u in (0 : ℝ)..s, a u)) * Real.exp (-(2 * δ * s)) * a s * (m s) ^ 2) := by
  have hamin : 0 < amin := ha_bd.1
  let A : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, a u
  let Φ : ℝ → ℝ := fun s => Real.exp (-(A s + 2 * r * s + 2 * δ * s)) * V s
  let g : ℝ → ℝ := fun s =>
    Real.exp (-(2 * r * s)) *
      (Real.exp (-(∫ u in (0 : ℝ)..s, a u)) * Real.exp (-(2 * δ * s)) * a s * (m s) ^ 2)
  have hA_cont_Icc : ∀ T : ℝ, 0 ≤ T → ContinuousOn A (Set.Icc 0 T) := fun T hT => by
    rw [← Set.uIcc_of_le hT]
    refine intervalIntegral.continuousOn_primitive_interval (μ := MeasureTheory.volume) ?_
    rw [Set.uIcc_of_le hT]
    exact (ha_cont.mono Set.Icc_subset_Ici_self).integrableOn_Icc
  have hΦ_eq : ∀ T : ℝ, 0 ≤ T → Φ T - Φ 0 = -(∫ s in (0 : ℝ)..T, g s) := by
    intro T hT
    have hcontΦ : ContinuousOn Φ (Set.Icc 0 T) := by
      have h1 : ContinuousOn (fun s => Real.exp (-(A s + 2 * r * s + 2 * δ * s))) (Set.Icc 0 T) := by
        refine Real.continuous_exp.comp_continuousOn ?_
        exact (((hA_cont_Icc T hT).add (continuousOn_const.mul continuousOn_id)).add
          (continuousOn_const.mul continuousOn_id)).neg
      exact h1.mul (hV_cont.mono fun x hx => hx.1)
    have hderivΦ : ∀ s ∈ Set.Ioo (0 : ℝ) T, HasDerivAt Φ (-g s) s := by
      intro s hs
      have hA_d : HasDerivAt A (a s) s := by
        have hI : IntervalIntegrable a MeasureTheory.volume 0 s :=
          ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hs.1) (ha_cont.mono Set.Icc_subset_Ici_self)
        have hmeas : StronglyMeasurableAtFilter a (nhds s) MeasureTheory.volume :=
          (ha_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs.1
        have hca : ContinuousAt a s := ha_cont.continuousAt (Ici_mem_nhds hs.1)
        exact intervalIntegral.integral_hasDerivAt_right hI hmeas hca
      have hexp_d : HasDerivAt (fun t => Real.exp (-(A t + 2 * r * t + 2 * δ * t)))
          (-(a s + 2 * r + 2 * δ) * Real.exp (-(A s + 2 * r * s + 2 * δ * s))) s := by
        have hlin : HasDerivAt (fun t => -(A t + 2 * r * t + 2 * δ * t)) (-(a s + 2 * r + 2 * δ)) s := by
          have h1 := ((hA_d.fun_add ((hasDerivAt_id' s).const_mul (2 * r))).fun_add
            ((hasDerivAt_id' s).const_mul (2 * δ))).fun_neg
          convert h1 using 1; ring
        have h2 := hlin.exp
        convert h2 using 1; ring
      have hprod := hexp_d.fun_mul (hV_ode s (le_of_lt hs.1))
      convert hprod using 1
      dsimp only [g, A]
      have hexp_split : Real.exp (-(∫ u in (0 : ℝ)..s, a u) - 2 * r * s - 2 * δ * s) =
          Real.exp (-(2 * r * s)) * (Real.exp (-(∫ u in (0 : ℝ)..s, a u)) * Real.exp (-(2 * δ * s))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [show -(∫ u in (0 : ℝ)..s, a u) - 2 * r * s - 2 * δ * s =
          -((∫ u in (0 : ℝ)..s, a u) + 2 * r * s + 2 * δ * s) by ring] at hexp_split
      rw [hexp_split]
      ring
    have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
      have h1 : ContinuousOn (fun s => Real.exp (-(2 * r * s))) (Set.Icc 0 T) := by fun_prop
      have h2 : ContinuousOn (fun s => Real.exp (-A s)) (Set.Icc 0 T) :=
        Real.continuous_exp.comp_continuousOn (hA_cont_Icc T hT).neg
      have h3 : ContinuousOn (fun s => Real.exp (-(2 * δ * s))) (Set.Icc 0 T) := by fun_prop
      have h4 : ContinuousOn a (Set.Icc 0 T) := ha_cont.mono fun x hx => hx.1
      have h5 : ContinuousOn (fun s => (m s) ^ 2) (Set.Icc 0 T) :=
        (hm_cont.mono fun x hx => hx.1).pow 2
      exact h1.mul (((h2.mul h3).mul h4).mul h5)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcontΦ hderivΦ
      (hg_cont.neg.intervalIntegrable_of_Icc hT)
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hΦ0 : Φ 0 = V 0 := by simp [Φ, A]
  have hA_ge : ∀ s : ℝ, 0 ≤ s → amin * s ≤ A s := by
    intro s hs
    have hle : ∫ u in (0 : ℝ)..s, amin ≤ ∫ u in (0 : ℝ)..s, a u :=
      intervalIntegral.integral_mono_on hs intervalIntegrable_const
        (ContinuousOn.intervalIntegrable_of_Icc hs (ha_cont.mono Set.Icc_subset_Ici_self))
        fun u hu => (ha_bd.2.2 u hu.1).1
    simpa [A, mul_comm] using hle
  have hg_int : MeasureTheory.IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    have hBnn : 0 ≤ B := le_trans (abs_nonneg (m 0)) (hB 0 le_rfl).1
    have hdom0 : MeasureTheory.IntegrableOn (fun s : ℝ => (amax * B ^ 2) * Real.exp ((-amin) * s))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by linarith : -amin < 0) 0).const_mul (amax * B ^ 2)
    have hdom : MeasureTheory.IntegrableOn (fun s : ℝ => (amax * B ^ 2) * Real.exp (-(amin * s)))
        (Set.Ioi (0 : ℝ)) :=
      hdom0.congr_fun (fun s _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hmeas : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
      have hg_cont : ContinuousOn g (Set.Ioi 0) := by
        have hA_cont : ContinuousOn A (Set.Ioi 0) := fun x hx =>
          ((hA_cont_Icc (x + 1) (by linarith [Set.mem_Ioi.mp hx])).continuousAt
            (Icc_mem_nhds (Set.mem_Ioi.mp hx) (lt_add_one x))).continuousWithinAt
        have h1 : ContinuousOn (fun s => Real.exp (-(2 * r * s))) (Set.Ioi 0) := by fun_prop
        have h2 : ContinuousOn (fun s => Real.exp (-A s)) (Set.Ioi 0) :=
          Real.continuous_exp.comp_continuousOn hA_cont.neg
        have h3 : ContinuousOn (fun s => Real.exp (-(2 * δ * s))) (Set.Ioi 0) := by fun_prop
        exact h1.mul (((h2.mul h3).mul (ha_cont.mono Set.Ioi_subset_Ici_self)).mul
          ((hm_cont.mono Set.Ioi_subset_Ici_self).pow 2))
      exact hg_cont.aestronglyMeasurable measurableSet_Ioi
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have ha_s := ha_bd.2.2 s hs0
    have hm_s := (hB s hs0).1
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
      abs_of_pos (lt_of_lt_of_le hamin ha_s.1), abs_pow]
    have he1 : Real.exp (-(2 * r * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have he2 : Real.exp (-(2 * δ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have heA : Real.exp (-A s) ≤ Real.exp (-(amin * s)) := Real.exp_le_exp.mpr (by linarith [hA_ge s hs0])
    have hm2 : |m s| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm_s 2
    have hinner : Real.exp (-A s) * Real.exp (-(2 * δ * s)) * a s * |m s| ^ 2 ≤
        Real.exp (-(amin * s)) * 1 * amax * B ^ 2 := by
      have ha_pos : 0 < a s := lt_of_lt_of_le hamin ha_s.1
      have h12 : Real.exp (-A s) * Real.exp (-(2 * δ * s)) ≤ Real.exp (-(amin * s)) * 1 :=
        mul_le_mul heA he2 (Real.exp_nonneg _) (Real.exp_nonneg _)
      have h123 : Real.exp (-A s) * Real.exp (-(2 * δ * s)) * a s ≤ Real.exp (-(amin * s)) * 1 * amax :=
        mul_le_mul h12 ha_s.2 (le_of_lt ha_pos) (mul_nonneg (Real.exp_nonneg _) zero_le_one)
      exact mul_le_mul h123 hm2 (sq_nonneg _)
        (mul_nonneg (mul_nonneg (Real.exp_nonneg _) zero_le_one) (le_trans (le_of_lt hamin) ha_bd.2.1))
    calc Real.exp (-(2 * r * s)) * (Real.exp (-A s) * Real.exp (-(2 * δ * s)) * a s * |m s| ^ 2)
        ≤ 1 * (Real.exp (-(amin * s)) * 1 * amax * B ^ 2) :=
          mul_le_mul he1 hinner
            (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
              (le_of_lt (lt_of_lt_of_le hamin ha_s.1))) (sq_nonneg _))
            zero_le_one
      _ = amax * B ^ 2 * Real.exp (-(amin * s)) := by ring
  have htend_int : Filter.Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, g s) Filter.atTop
      (nhds (∫ s in Set.Ioi (0 : ℝ), g s)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hg_int Filter.tendsto_id
  have htend_Φ : Filter.Tendsto Φ Filter.atTop (nhds 0) := by
    have hBnn : 0 ≤ B := le_trans (abs_nonneg (m 0)) (hB 0 le_rfl).1
    have h0 : Filter.Tendsto (fun T : ℝ => B * Real.exp (-(amin * T))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun T : ℝ => -(amin * T)) Filter.atTop Filter.atBot := by
        simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -amin < 0) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul B
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    dsimp only [Φ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (-(A T + 2 * r * T + 2 * δ * T)) ≤ Real.exp (-(amin * T)) :=
      Real.exp_le_exp.mpr (by nlinarith [hA_ge T hT])
    calc Real.exp (-(A T + 2 * r * T + 2 * δ * T)) * |V T|
        ≤ Real.exp (-(amin * T)) * B := mul_le_mul he (hB T hT).2 (abs_nonneg _) (Real.exp_nonneg _)
      _ = B * Real.exp (-(amin * T)) := mul_comm _ _
  have htend_lhs : Filter.Tendsto (fun T : ℝ => V 0 - Φ T) Filter.atTop (nhds (V 0)) := by
    simpa using tendsto_const_nhds.sub htend_Φ
  have htend_eq : Filter.Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, g s) Filter.atTop (nhds (V 0)) := by
    refine htend_lhs.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    linarith [hΦ_eq T hT, hΦ0]
  exact tendsto_nhds_unique htend_eq htend_int

private lemma smc_baseline_laplace (r : ℝ) (hr : 0 ≤ r) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * r * s)) * Real.exp (-s) = 1 / (2 * r + 1) := by
  have hrew : (fun s : ℝ => Real.exp (-(2 * r * s)) * Real.exp (-s)) =
      fun s : ℝ => Real.exp ((-(2 * r + 1)) * s) := by
    funext s; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_exp_mul_Ioi (by linarith : -(2 * r + 1) < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  have h2r : 2 * r + 1 ≠ 0 := by linarith
  field_simp [h2r]

private lemma smc_known_ode_unique (f_smc P₁ q₁ P₂ q₂ : ℝ → ℝ) (κ δ Pmin Pmax qmin qmax T : ℝ)
    (hκ : 0 < κ) (hδ : 0 ≤ δ) (hPmin : 0 < Pmin) (hqmin : 0 < qmin) (hT : 0 ≤ T)
    (hf_cont : ContinuousOn f_smc (Set.Icc 0 T))
    (hode1 : SatisfiesSMCKnownODE κ δ f_smc P₁ q₁)
    (hode2 : SatisfiesSMCKnownODE κ δ f_smc P₂ q₂)
    (hP0 : P₁ 0 = P₂ 0) (hq0 : q₁ 0 = q₂ 0)
    (hboxes : ∀ s ∈ Set.Icc 0 T,
      Pmin ≤ P₁ s ∧ P₁ s ≤ Pmax ∧ Pmin ≤ P₂ s ∧ P₂ s ≤ Pmax ∧
      qmin ≤ q₁ s ∧ q₁ s ≤ qmax ∧ qmin ≤ q₂ s ∧ q₂ s ≤ qmax) :
    ∀ s ∈ Set.Icc 0 T, P₁ s = P₂ s ∧ q₁ s = q₂ s := by
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    (hf_cont.norm)
  set Fmax : ℝ := ‖f_smc s_max‖ + 1
  have hFmax_pos : 0 < Fmax := by positivity
  have hf_le : ∀ s ∈ Set.Icc 0 T, |f_smc s| ≤ Fmax := fun s hs => by
    have : ‖f_smc s‖ ≤ ‖f_smc s_max‖ := hs_max hs
    rw [Real.norm_eq_abs] at this
    linarith
  let box : Set (ℝ × ℝ) := {p : ℝ × ℝ | Pmin ≤ p.1 ∧ p.1 ≤ Pmax ∧ qmin ≤ p.2 ∧ p.2 ≤ qmax}
  let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun s p =>
    (-(κ * Real.exp (-(δ * s))) / p.2, f_smc s / p.1 ^ 2)
  have hPmax_pos : 0 < Pmax := by
    have h0 := hboxes 0 ⟨le_rfl, hT⟩
    linarith
  let K_real : ℝ := max (κ / qmin ^ 2) (Fmax * (2 * Pmax) / Pmin ^ 4)
  have hK_nn : 0 ≤ K_real := by positivity
  let K : NNReal := ⟨K_real, hK_nn⟩
  have hv_lip : ∀ s ∈ Set.Ico 0 T, LipschitzOnWith K (v s) box := by
    intro s hs p₁ hp₁ p₂ hp₂
    rw [edist_dist, edist_dist]
    have hdist_le : dist (v s p₁) (v s p₂) ≤ K_real * dist p₁ p₂ := by
      rw [Prod.dist_eq, max_le_iff]
      have h1 : dist p₁.1 p₂.1 ≤ dist p₁ p₂ := by rw [Prod.dist_eq]; exact le_max_left _ _
      have h2 : dist p₁.2 p₂.2 ≤ dist p₁ p₂ := by rw [Prod.dist_eq]; exact le_max_right _ _
      rw [Real.dist_eq] at h1 h2 ⊢
      have hq1_pos : 0 < p₁.2 := lt_of_lt_of_le hqmin hp₁.2.2.1
      have hq2_pos : 0 < p₂.2 := lt_of_lt_of_le hqmin hp₂.2.2.1
      have hP1_pos : 0 < p₁.1 := lt_of_lt_of_le hPmin hp₁.1
      have hP2_pos : 0 < p₂.1 := lt_of_lt_of_le hPmin hp₂.1
      constructor
      · dsimp only [v]
        have hdiff : -(κ * Real.exp (-(δ * s))) / p₁.2 - -(κ * Real.exp (-(δ * s))) / p₂.2 =
            (κ * Real.exp (-(δ * s))) * (p₁.2 - p₂.2) / (p₁.2 * p₂.2) := by
          field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]; ring
        rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hκ (Real.exp_pos _)),
          abs_of_pos (mul_pos hq1_pos hq2_pos)]
        have hexp : Real.exp (-(δ * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hden : qmin ^ 2 ≤ p₁.2 * p₂.2 := by nlinarith [hp₁.2.2.1, hp₂.2.2.1]
        have hK1 : κ / qmin ^ 2 ≤ K_real := le_max_left _ _
        calc κ * Real.exp (-(δ * s)) * |p₁.2 - p₂.2| / (p₁.2 * p₂.2)
            ≤ (κ * 1 * |p₁.2 - p₂.2|) / qmin ^ 2 := by
              apply div_le_div₀ (by positivity) _ (by positivity) hden
              gcongr
          _ = (κ / qmin ^ 2) * |p₁.2 - p₂.2| := by ring
          _ ≤ K_real * dist p₁ p₂ := mul_le_mul hK1 h2 (abs_nonneg _) hK_nn
      · dsimp only [v]
        rw [Real.dist_eq]
        have hdiff : f_smc s / p₁.1 ^ 2 - f_smc s / p₂.1 ^ 2 =
            f_smc s * (p₂.1 + p₁.1) * (p₂.1 - p₁.1) / (p₁.1 ^ 2 * p₂.1 ^ 2) := by
          field_simp [ne_of_gt hP1_pos, ne_of_gt hP2_pos]; ring
        rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < p₂.1 + p₁.1),
          abs_of_pos (by positivity : 0 < p₁.1 ^ 2 * p₂.1 ^ 2), abs_sub_comm p₂.1 p₁.1]
        have hsum : p₂.1 + p₁.1 ≤ 2 * Pmax := by linarith [hp₁.2.1, hp₂.2.1]
        have hden : Pmin ^ 4 ≤ p₁.1 ^ 2 * p₂.1 ^ 2 := by
          have h1' : Pmin ^ 2 ≤ p₁.1 ^ 2 := pow_le_pow_left₀ (le_of_lt hPmin) hp₁.1 2
          have h2' : Pmin ^ 2 ≤ p₂.1 ^ 2 := pow_le_pow_left₀ (le_of_lt hPmin) hp₂.1 2
          nlinarith
        have hK2 : Fmax * (2 * Pmax) / Pmin ^ 4 ≤ K_real := le_max_right _ _
        calc |f_smc s| * (p₂.1 + p₁.1) * |p₁.1 - p₂.1| / (p₁.1 ^ 2 * p₂.1 ^ 2)
            ≤ (Fmax * (2 * Pmax) * |p₁.1 - p₂.1|) / Pmin ^ 4 := by
              apply div_le_div₀ (by positivity) _ (by positivity) hden
              have hf' := hf_le s ⟨hs.1, le_of_lt hs.2⟩
              have hprod : |f_smc s| * (p₂.1 + p₁.1) ≤ Fmax * (2 * Pmax) :=
                mul_le_mul hf' hsum (by positivity) (le_of_lt hFmax_pos)
              exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
          _ = (Fmax * (2 * Pmax) / Pmin ^ 4) * |p₁.1 - p₂.1| := by ring
          _ ≤ K_real * dist p₁ p₂ := mul_le_mul hK2 h1 (abs_nonneg _) hK_nn
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    exact ENNReal.ofReal_le_ofReal hdist_le
  have hcont1 : ContinuousOn (fun s => (P₁ s, q₁ s)) (Set.Icc 0 T) := fun s hs =>
    ((hode1 s hs.1).1.continuousAt.prodMk (hode1 s hs.1).2.continuousAt).continuousWithinAt
  have hcont2 : ContinuousOn (fun s => (P₂ s, q₂ s)) (Set.Icc 0 T) := fun s hs =>
    ((hode2 s hs.1).1.continuousAt.prodMk (hode2 s hs.1).2.continuousAt).continuousWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_right hv_lip hcont1
    (fun s hs => ((hode1 s hs.1).1.prodMk (hode1 s hs.1).2).hasDerivWithinAt)
    (fun s hs => ⟨(hboxes s ⟨hs.1, le_of_lt hs.2⟩).1, (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.1,
      (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.2.2.1, (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.2.2.2.1⟩)
    hcont2
    (fun s hs => ((hode2 s hs.1).1.prodMk (hode2 s hs.1).2).hasDerivWithinAt)
    (fun s hs => ⟨(hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.1, (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.2.1,
      (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.2.2.2.2.1, (hboxes s ⟨hs.1, le_of_lt hs.2⟩).2.2.2.2.2.2.2⟩)
    (Prod.ext hP0 hq0)
  intro s hs
  have h := heq hs
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private lemma smc_energy_conserved (X v : ℝ → ℝ)
    (hLV : SatisfiesLVSystem X v) (hpos : ∀ t : ℝ, 0 < X t ∧ 0 < v t) :
    ∀ t : ℝ, smcEnergy (X t) (v t) = smcEnergy (X 0) (v 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => smcEnergy (X s) (v s)) 0 t := by
    intro t
    have hX := (hLV t).1
    have hv := (hLV t).2
    have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
    have hvne : v t ≠ 0 := ne_of_gt (hpos t).2
    have hd1 : HasDerivAt (fun s => Real.log (X s)) ((X t * (1 - v t)) / X t) t :=
      hX.log hXne
    have hd2 : HasDerivAt (fun s => 1 / X s) (-(X t * (1 - v t)) / (X t) ^ 2) t := by
      have h := hX.fun_inv hXne
      simpa only [one_div] using h
    have hd3 : HasDerivAt (fun s => Real.log (v s)) (((v t) ^ 2 * (1 - 1 / X t)) / v t) t :=
      hv.log hvne
    have hd4 : HasDerivAt (fun s => 1 / v s) (-((v t) ^ 2 * (1 - 1 / X t)) / (v t) ^ 2) t := by
      have h := hv.fun_inv hvne
      simpa only [one_div] using h
    have hsum := ((hd1.fun_add hd2).fun_add hd3).fun_add hd4
    unfold smcEnergy
    convert hsum using 1
    field_simp [hXne, hvne]
    ring
  intro t
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

private lemma smc_log_energy_coercive (x y : ℝ) :
    2 ≤ smcLogEnergy x y ∧
    (smcLogEnergy x y = 2 ↔ x = 0 ∧ y = 0) ∧
    |x| ≤ smcLogEnergy x y ∧ |y| ≤ smcLogEnergy x y := by
  have h1d : ∀ u : ℝ, 1 ≤ u + Real.exp (-u) := fun u => by
    have := Real.add_one_le_exp (-u)
    linarith
  have h1d_eq : ∀ u : ℝ, u + Real.exp (-u) = 1 ↔ u = 0 := by
    intro u
    constructor
    · intro h
      by_contra hne
      have hlt : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (neg_ne_zero.mpr hne)
      linarith
    · rintro rfl; simp
  have h1d_abs : ∀ u : ℝ, |u| ≤ u + Real.exp (-u) + 1 := by
    intro u
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu]
      set t : ℝ := -u
      have ht : 0 ≤ t := by dsimp only [t]; linarith
      have hexp2 : t ^ 2 / 2 + t + 1 ≤ Real.exp t := by
        have h := Real.sum_le_exp_of_nonneg ht 3
        simp [Finset.sum_range_succ] at h
        linarith
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
      have hu_eq : u = -t := by dsimp only [t]; ring
      rw [hu_eq, neg_neg]
      nlinarith
  unfold smcLogEnergy
  refine ⟨by linarith [h1d x, h1d y], ?_, by linarith [h1d_abs x, h1d y], by linarith [h1d_abs y, h1d x]⟩
  constructor
  · intro h
    have hx : x + Real.exp (-x) = 1 := by linarith [h1d x, h1d y]
    have hy : y + Real.exp (-y) = 1 := by linarith [h1d x, h1d y]
    exact ⟨(h1d_eq x).mp hx, (h1d_eq y).mp hy⟩
  · rintro ⟨rfl, rfl⟩; norm_num

private noncomputable def clampR (R u : ℝ) : ℝ := max (-R) (min R u)

private lemma clampR_bounds {R : ℝ} (hR : 0 ≤ R) (u : ℝ) :
    -R ≤ clampR R u ∧ clampR R u ≤ R := by
  unfold clampR
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampR_eq_self {R u : ℝ} (h1 : -R ≤ u) (h2 : u ≤ R) : clampR R u = u := by
  unfold clampR
  rw [min_eq_right h2, max_eq_right h1]

private lemma clampR_lip (R : ℝ) (u v : ℝ) : |clampR R u - clampR R v| ≤ |u - v| := by
  unfold clampR
  have h1 : |min R u - min R v| ≤ |u - v| := by
    rcases le_total R u with hu | hu <;> rcases le_total R v with hv | hv
    · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hu, min_eq_right hv]
  have h2 : |max (-R) (min R u) - max (-R) (min R v)| ≤ |min R u - min R v| := by
    rcases le_total (-R) (min R u) with hu | hu <;> rcases le_total (-R) (min R v) with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]
    · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  exact h2.trans h1

private lemma lv_global_orbit_exists (c : ℝ) (hc : 0 < c) :
    ∃ X v : ℝ → ℝ,
      SatisfiesLVSystem X v ∧ X 0 = c ∧ v 0 = c ∧
      (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, lo ≤ X t ∧ X t ≤ hi ∧ lo ≤ v t ∧ v t ≤ hi) := by
  set x0 : ℝ := Real.log c
  set E0 : ℝ := smcLogEnergy x0 x0
  have hE0_ge2 : 2 ≤ E0 := (smc_log_energy_coercive x0 x0).1
  set R : ℝ := E0 + 2
  have hR_pos : 0 < R := by linarith
  let fcut : ℝ × ℝ → ℝ × ℝ := fun p =>
    (1 - Real.exp (clampR R p.2),
      Real.exp (clampR R p.2) * (1 - Real.exp (-clampR R p.1)))
  let L_real : ℝ := 1 + Real.exp R + Real.exp (2 * R)
  have hL_nn : 0 ≤ L_real := by positivity
  let L : NNReal := ⟨L_real, hL_nn⟩
  let K_real : ℝ := Real.exp R + 2 * Real.exp (2 * R)
  have hK_nn : 0 ≤ K_real := by positivity
  let K : NNReal := ⟨K_real, hK_nn⟩
  have hf_bd : ∀ p : ℝ × ℝ, ‖fcut p‖ ≤ L_real := by
    intro p
    rw [Prod.norm_def, max_le_iff]
    have hcy := clampR_bounds (le_of_lt hR_pos) p.2
    have hcx := clampR_bounds (le_of_lt hR_pos) p.1
    have hey : Real.exp (clampR R p.2) ≤ Real.exp R := Real.exp_le_exp.mpr hcy.2
    have hex : Real.exp (-clampR R p.1) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [hcx.1])
    constructor
    · rw [Real.norm_eq_abs]
      calc |1 - Real.exp (clampR R p.2)| ≤ |1| + |Real.exp (clampR R p.2)| := abs_sub _ _
        _ = 1 + Real.exp (clampR R p.2) := by rw [abs_one, abs_of_pos (Real.exp_pos _)]
        _ ≤ L_real := by dsimp only [L_real]; linarith [Real.exp_pos (2 * R)]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 : |1 - Real.exp (-clampR R p.1)| ≤ 1 + Real.exp R := by
        calc |1 - Real.exp (-clampR R p.1)| ≤ 1 + Real.exp (-clampR R p.1) := by
              simpa [abs_one, abs_of_pos (Real.exp_pos _)] using abs_sub (1 : ℝ) (Real.exp (-clampR R p.1))
          _ ≤ 1 + Real.exp R := by linarith
      calc Real.exp (clampR R p.2) * |1 - Real.exp (-clampR R p.1)|
          ≤ Real.exp R * (1 + Real.exp R) := mul_le_mul hey h1 (abs_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp R + Real.exp (2 * R) := by rw [mul_add, mul_one, ← Real.exp_add]; congr 2; ring
        _ ≤ L_real := by dsimp only [L_real]; linarith
  have hexp_lip : ∀ u v : ℝ, -R ≤ u → u ≤ R → -R ≤ v → v ≤ R →
      |Real.exp u - Real.exp v| ≤ Real.exp R * |u - v| := by
    intro u v hu1 hu2 hv1 hv2
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp) (s := Set.Icc (-R) R)
      (fun z _ => Real.differentiableAt_exp)
      (fun z hz => by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr hz.2)
      (convex_Icc (-R) R) ⟨hv1, hv2⟩ ⟨hu1, hu2⟩
    simpa [Real.norm_eq_abs] using hmvt
  have hf_lip : LipschitzWith K fcut := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
    change dist (fcut p₁) (fcut p₂) ≤ K_real * dist p₁ p₂
    rw [Prod.dist_eq, max_le_iff]
    have hdx : |p₁.1 - p₂.1| ≤ dist p₁ p₂ := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hdy : |p₁.2 - p₂.2| ≤ dist p₁ p₂ := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hcx1 := clampR_bounds (le_of_lt hR_pos) p₁.1
    have hcx2 := clampR_bounds (le_of_lt hR_pos) p₂.1
    have hcy1 := clampR_bounds (le_of_lt hR_pos) p₁.2
    have hcy2 := clampR_bounds (le_of_lt hR_pos) p₂.2
    have hlip_y : |Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)| ≤ Real.exp R * dist p₁ p₂ :=
      (hexp_lip _ _ hcy1.1 hcy1.2 hcy2.1 hcy2.2).trans
        (mul_le_mul_of_nonneg_left ((clampR_lip R p₁.2 p₂.2).trans hdy) (Real.exp_nonneg _))
    have hlip_nx : |Real.exp (-clampR R p₁.1) - Real.exp (-clampR R p₂.1)| ≤ Real.exp R * dist p₁ p₂ := by
      have h := hexp_lip (-clampR R p₁.1) (-clampR R p₂.1)
        (by linarith [hcx1.2]) (by linarith [hcx1.1]) (by linarith [hcx2.2]) (by linarith [hcx2.1])
      rw [show -clampR R p₁.1 - -clampR R p₂.1 = -(clampR R p₁.1 - clampR R p₂.1) by ring, abs_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left ((clampR_lip R p₁.1 p₂.1).trans hdx) (Real.exp_nonneg _))
    constructor
    · rw [Real.dist_eq]
      dsimp only [fcut]
      rw [show (1 - Real.exp (clampR R p₁.2)) - (1 - Real.exp (clampR R p₂.2)) =
          -(Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)) by ring, abs_neg]
      calc |Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)|
          ≤ Real.exp R * dist p₁ p₂ := hlip_y
        _ ≤ K_real * dist p₁ p₂ :=
            mul_le_mul_of_nonneg_right (by dsimp only [K_real]; linarith [Real.exp_pos (2 * R)]) dist_nonneg
    · rw [Real.dist_eq]
      dsimp only [fcut]
      have hsplit : Real.exp (clampR R p₁.2) * (1 - Real.exp (-clampR R p₁.1)) -
          Real.exp (clampR R p₂.2) * (1 - Real.exp (-clampR R p₂.1)) =
          (Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)) * (1 - Real.exp (-clampR R p₁.1)) -
          Real.exp (clampR R p₂.2) * (Real.exp (-clampR R p₁.1) - Real.exp (-clampR R p₂.1)) := by ring
      rw [hsplit]
      have h1 : |1 - Real.exp (-clampR R p₁.1)| ≤ 1 + Real.exp R := by
        calc |1 - Real.exp (-clampR R p₁.1)| ≤ 1 + Real.exp (-clampR R p₁.1) := by
              simpa [abs_one, abs_of_pos (Real.exp_pos _)] using abs_sub (1 : ℝ) (Real.exp (-clampR R p₁.1))
          _ ≤ 1 + Real.exp R := by linarith [Real.exp_le_exp.mpr (by linarith [hcx1.1] : -clampR R p₁.1 ≤ R)]
      have hey2 : Real.exp (clampR R p₂.2) ≤ Real.exp R := Real.exp_le_exp.mpr hcy2.2
      have h2R : Real.exp R * Real.exp R = Real.exp (2 * R) := by rw [← Real.exp_add]; congr 1; ring
      calc |((Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)) * (1 - Real.exp (-clampR R p₁.1))) -
              Real.exp (clampR R p₂.2) * (Real.exp (-clampR R p₁.1) - Real.exp (-clampR R p₂.1))|
          ≤ |(Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)) * (1 - Real.exp (-clampR R p₁.1))| +
            |Real.exp (clampR R p₂.2) * (Real.exp (-clampR R p₁.1) - Real.exp (-clampR R p₂.1))| := abs_sub _ _
        _ = |Real.exp (clampR R p₁.2) - Real.exp (clampR R p₂.2)| * |1 - Real.exp (-clampR R p₁.1)| +
            Real.exp (clampR R p₂.2) * |Real.exp (-clampR R p₁.1) - Real.exp (-clampR R p₂.1)| := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ (Real.exp R * dist p₁ p₂) * (1 + Real.exp R) +
            Real.exp R * (Real.exp R * dist p₁ p₂) := by
              gcongr
        _ = (Real.exp R + 2 * (Real.exp R * Real.exp R)) * dist p₁ p₂ := by ring
        _ = K_real * dist p₁ p₂ := by rw [h2R]
  have hex_N : ∀ N : ℕ, ∃ α : ℝ → ℝ × ℝ, α 0 = (x0, x0) ∧
      ∀ t ∈ Set.Icc (-(N : ℝ)) (N : ℝ),
        HasDerivWithinAt α (fcut (α t)) (Set.Icc (-(N : ℝ)) (N : ℝ)) t := by
    intro N
    have hPL : IsPicardLindelof (fun _ : ℝ => fcut)
        (⟨0, by simp⟩ : Set.Icc (-(N : ℝ)) (N : ℝ)) (x0, x0) (L * (N : NNReal)) 0 L K :=
      { lipschitzOnWith := fun _ _ => hf_lip.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ p _ => hf_bd p
        mul_max_le := by
          change (L : ℝ) * max ((N : ℝ) - 0) (0 - -(N : ℝ)) ≤ ((L * (N : NNReal) : NNReal) : ℝ) - (0 : ℝ)
          simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_mul, NNReal.coe_natCast]
          exact le_rfl }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα_deriv using hex_N
  have hα_agree : ∀ (N M : ℕ) (t : ℝ), t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) → N ≤ M → α N t = α M t := by
    intro N M t ht hNM
    have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have hsub : Set.Icc (-(N : ℝ)) (N : ℝ) ⊆ Set.Icc (-(M : ℝ)) (M : ℝ) :=
      Set.Icc_subset_Icc (by linarith) hNM_R
    have hcontN : ContinuousOn (α N) (Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      fun s hs => (hα_deriv N s hs).continuousWithinAt
    have hcontM : ContinuousOn (α M) (Set.Icc (-(N : ℝ)) (N : ℝ)) :=
      ContinuousOn.mono (fun s hs => (hα_deriv M s hs).continuousWithinAt) hsub
    rcases le_total 0 t with ht0 | ht0
    · have hsub0 : Set.Icc (0 : ℝ) (N : ℝ) ⊆ Set.Icc (-(N : ℝ)) (N : ℝ) :=
        Set.Icc_subset_Icc_left (by linarith [Nat.cast_nonneg (α := ℝ) N])
      have hmem_Ici : ∀ s ∈ Set.Ico (0 : ℝ) (N : ℝ),
          Set.Icc (-(N : ℝ)) (N : ℝ) ∈ nhdsWithin s (Set.Ici s) := by
        intro s hs
        refine Filter.mem_of_superset
          (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2))) ?_
        intro u hu
        exact hsub0 ⟨le_trans hs.1 hu.1, le_of_lt hu.2⟩
      have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => fcut) (s := fun _ => Set.univ)
        (K := K) (a := 0) (b := (N : ℝ))
        (fun _ _ => hf_lip.lipschitzOnWith)
        (hcontN.mono hsub0)
        (fun s hs => (hα_deriv N s (hsub0 ⟨hs.1, le_of_lt hs.2⟩)).mono_of_mem_nhdsWithin (hmem_Ici s hs))
        (fun _ _ => Set.mem_univ _)
        (hcontM.mono hsub0)
        (fun s hs => (hα_deriv M s (hsub (hsub0 ⟨hs.1, le_of_lt hs.2⟩))).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (hmem_Ici s hs) hsub))
        (fun _ _ => Set.mem_univ _)
        (by rw [hα0 N, hα0 M])
      exact huniq ⟨ht0, ht.2⟩
    · have hf_neg_lip : LipschitzWith K (fun p => -fcut p) := by
        refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
        simpa [dist_neg_neg] using hf_lip.dist_le_mul p₁ p₂
      have hrev_deriv : ∀ (K' : ℕ), N ≤ K' → ∀ s ∈ Set.Ico (0 : ℝ) (N : ℝ),
          HasDerivWithinAt (fun u => α K' (-u)) (-fcut (α K' (-s))) (Set.Ici s) s := by
        intro K' hK' s hs
        have hK'_R : (N : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'
        have hmem : -s ∈ Set.Icc (-(K' : ℝ)) (K' : ℝ) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hd_K' := hα_deriv K' (-s) hmem
        have hneg_d : HasDerivWithinAt (fun u : ℝ => -u) (-1) (Set.Icc s (N : ℝ)) s :=
          (hasDerivAt_id' s).fun_neg.hasDerivWithinAt
        have hmaps : Set.MapsTo (fun u : ℝ => -u) (Set.Icc s (N : ℝ)) (Set.Icc (-(K' : ℝ)) (K' : ℝ)) :=
          fun u hu => ⟨by linarith [hu.2], by linarith [hs.1, hu.1]⟩
        have hcomp := hd_K'.scomp s hneg_d hmaps
        have hsub_mem : Set.Icc s (N : ℝ) ∈ nhdsWithin s (Set.Ici s) := by
          refine Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hs.2))) ?_
          intro u hu
          exact ⟨hu.1, le_of_lt hu.2⟩
        have h1 := hcomp.mono_of_mem_nhdsWithin hsub_mem
        simpa [Function.comp_def] using h1
      have hcontN_rev : ContinuousOn (fun u => α N (-u)) (Set.Icc 0 (N : ℝ)) :=
        hcontN.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcontM_rev : ContinuousOn (fun u => α M (-u)) (Set.Icc 0 (N : ℝ)) :=
        hcontM.comp continuous_neg.continuousOn fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have huniq := ODE_solution_unique_of_mem_Icc_right (v := fun _ p => -fcut p) (s := fun _ => Set.univ)
        (K := K) (a := 0) (b := (N : ℝ))
        (fun _ _ => hf_neg_lip.lipschitzOnWith)
        hcontN_rev
        (hrev_deriv N le_rfl)
        (fun _ _ => Set.mem_univ _)
        hcontM_rev
        (hrev_deriv M hNM)
        (fun _ _ => Set.mem_univ _)
        (by simp [hα0 N, hα0 M])
      have hneg := huniq (x := -t) ⟨by linarith, by linarith [ht.1]⟩
      simpa using hneg
  let γ : ℝ → ℝ × ℝ := fun t => α (Nat.ceil |t| + 1) t
  have hγ_eq : ∀ (N : ℕ) (t : ℝ), |t| < (N : ℝ) → γ t = α N t := by
    intro N t ht
    set M := Nat.ceil |t| + 1
    have htM : t ∈ Set.Icc (-(M : ℝ)) (M : ℝ) := by
      have h1 : |t| ≤ (M : ℝ) := by
        have := Nat.le_ceil |t|
        dsimp only [M]; push_cast; linarith
      exact abs_le.mp h1
    have htN : t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := abs_le.mp (le_of_lt ht)
    rcases le_total M N with hMN | hNM
    · exact hα_agree M N t htM hMN
    · exact (hα_agree N M t htN hNM).symm
  have hγ0 : γ 0 = (x0, x0) := by
    have h := hγ_eq 1 0 (by norm_num)
    rw [h, hα0 1]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (fcut (γ t)) t := by
    intro t
    set N := Nat.ceil |t| + 2
    have hlt : |t| < (N : ℝ) - 1 := by
      have h1 : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      dsimp only [N]; push_cast; linarith
    have hmem_Ioo : t ∈ Set.Ioo (-(N : ℝ)) (N : ℝ) := by
      have := abs_lt.mp (by linarith : |t| < (N : ℝ))
      exact this
    have hdN : HasDerivAt (α N) (fcut (α N t)) t :=
      (hα_deriv N t (Set.Ioo_subset_Icc_self hmem_Ioo)).hasDerivAt (Icc_mem_nhds hmem_Ioo.1 hmem_Ioo.2)
    have hev : γ =ᶠ[nhds t] α N := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem_Ioo] with s hs
      exact hγ_eq N s (abs_lt.mpr hs)
    rw [hγ_eq N t (abs_lt.mpr hmem_Ioo)]
    exact hdN.congr_of_eventuallyEq hev
  -- Clopen energy conservation on ℝ!
  let S : Set ℝ := {t : ℝ | smcLogEnergy (γ t).1 (γ t).2 = E0}
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun t => smcLogEnergy (γ t).1 (γ t).2) := by
      unfold smcLogEnergy
      have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
      have hx : Continuous (fun t => (γ t).1) := continuous_fst.comp hγc
      have hy : Continuous (fun t => (γ t).2) := continuous_snd.comp hγc
      fun_prop
    exact isClosed_eq hcont continuous_const
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t₀ ht₀
    have hbd0 : |(γ t₀).1| < R ∧ |(γ t₀).2| < R := by
      have hc0 := smc_log_energy_coercive (γ t₀).1 (γ t₀).2
      change smcLogEnergy (γ t₀).1 (γ t₀).2 = E0 at ht₀
      exact ⟨by linarith [hc0.2.2.1], by linarith [hc0.2.2.2]⟩
    have hγc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_deriv t).continuousAt
    have hopen_ball : IsOpen {t : ℝ | |(γ t).1| < R ∧ |(γ t).2| < R} :=
      (isOpen_lt (continuous_abs.comp (continuous_fst.comp hγc)) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (continuous_snd.comp hγc)) continuous_const)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_ball t₀ hbd0
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    have hderiv_on : ∀ s ∈ Metric.ball t₀ δ,
        HasDerivAt (fun u => smcLogEnergy (γ u).1 (γ u).2) 0 s := by
      intro s hs
      have hbd := hδ_sub hs
      have hcx : clampR R (γ s).1 = (γ s).1 :=
        clampR_eq_self (by linarith [(abs_lt.mp hbd.1).1]) (by linarith [(abs_lt.mp hbd.1).2])
      have hcy : clampR R (γ s).2 = (γ s).2 :=
        clampR_eq_self (by linarith [(abs_lt.mp hbd.2).1]) (by linarith [(abs_lt.mp hbd.2).2])
      have hd1 : HasDerivAt (fun u => (γ u).1) (1 - Real.exp (γ s).2) s := by
        have h := (hγ_deriv s).fst
        dsimp only [fcut] at h
        rwa [hcy] at h
      have hd2 : HasDerivAt (fun u => (γ u).2) (Real.exp (γ s).2 * (1 - Real.exp (-(γ s).1))) s := by
        have h := (hγ_deriv s).snd
        dsimp only [fcut] at h
        rwa [hcx, hcy] at h
      have hde1 : HasDerivAt (fun u => Real.exp (-(γ u).1)) (-(1 - Real.exp (γ s).2) * Real.exp (-(γ s).1)) s := by
        have h := hd1.fun_neg.exp
        convert h using 1; ring
      have hde2 : HasDerivAt (fun u => Real.exp (-(γ u).2))
          (-(Real.exp (γ s).2 * (1 - Real.exp (-(γ s).1))) * Real.exp (-(γ s).2)) s := by
        have h := hd2.fun_neg.exp
        convert h using 1; ring
      have hsum := ((hd1.fun_add hde1).fun_add hd2).fun_add hde2
      unfold smcLogEnergy
      convert hsum using 1
      have hmul : Real.exp (γ s).2 * Real.exp (-(γ s).2) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (1 - Real.exp (-(γ s).1)) * hmul
    have hconst : smcLogEnergy (γ t).1 (γ t).2 = smcLogEnergy (γ t₀).1 (γ t₀).2 := by
      have hball_uIcc : ∀ s ∈ Set.uIcc t₀ t, s ∈ Metric.ball t₀ δ := by
        intro s hs
        rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
        rcases le_total t₀ t with hle | hle
        · rw [Set.uIcc_of_le hle] at hs
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          have : t - t₀ < δ := lt_of_le_of_lt (le_abs_self _) ht
          linarith [hs.2]
        · rw [Set.uIcc_of_ge hle] at hs
          rw [abs_of_nonpos (sub_nonpos.mpr hs.2)]
          have : -(t - t₀) < δ := lt_of_le_of_lt (neg_le_abs _) ht
          linarith [hs.1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => smcLogEnergy (γ u).1 (γ u).2) (f' := fun _ => (0 : ℝ))
        (a := t₀) (b := t)
        (fun s hs => hderiv_on s (hball_uIcc s hs))
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      linarith
    change smcLogEnergy (γ t).1 (γ t).2 = E0
    rw [hconst]
    exact ht₀
  have hS_univ : ∀ t : ℝ, smcLogEnergy (γ t).1 (γ t).2 = E0 := by
    have hne : S.Nonempty := ⟨0, by change smcLogEnergy (γ 0).1 (γ 0).2 = E0; rw [hγ0]⟩
    have hclopen : IsClopen S := ⟨hS_closed, hS_open⟩
    have huniv := isClopen_iff.mp hclopen |>.resolve_left hne.ne_empty
    intro t
    have : t ∈ S := huniv.symm ▸ Set.mem_univ t
    exact this
  let X : ℝ → ℝ := fun t => Real.exp (γ t).1
  let v : ℝ → ℝ := fun t => Real.exp (γ t).2
  have hLV : SatisfiesLVSystem X v := by
    intro t
    have hcoerc := smc_log_energy_coercive (γ t).1 (γ t).2
    have hE := hS_univ t
    have hcx : clampR R (γ t).1 = (γ t).1 :=
      clampR_eq_self (by linarith [(abs_le.mp (hE ▸ hcoerc.2.2.1)).1])
        (by linarith [(abs_le.mp (hE ▸ hcoerc.2.2.1)).2])
    have hcy : clampR R (γ t).2 = (γ t).2 :=
      clampR_eq_self (by linarith [(abs_le.mp (hE ▸ hcoerc.2.2.2)).1])
        (by linarith [(abs_le.mp (hE ▸ hcoerc.2.2.2)).2])
    have hd1 : HasDerivAt (fun u => (γ u).1) (1 - v t) t := by
      have h := (hγ_deriv t).fst
      dsimp only [fcut] at h
      rwa [hcy] at h
    have hd2 : HasDerivAt (fun u => (γ u).2) (v t * (1 - 1 / X t)) t := by
      have h := (hγ_deriv t).snd
      dsimp only [fcut] at h
      rw [hcx, hcy, Real.exp_neg, ← one_div] at h
      exact h
    refine ⟨?_, ?_⟩
    · exact hd1.exp
    · have h := hd2.exp
      convert h using 1; ring
  refine ⟨X, v, hLV, ?_, ?_, Real.exp (-E0), Real.exp E0, Real.exp_pos _, ?_⟩
  · dsimp only [X]; rw [hγ0]; exact Real.exp_log hc
  · dsimp only [v]; rw [hγ0]; exact Real.exp_log hc
  · intro t
    have hcoerc := smc_log_energy_coercive (γ t).1 (γ t).2
    have hE := hS_univ t
    have hx := abs_le.mp (hE ▸ hcoerc.2.2.1)
    have hy := abs_le.mp (hE ▸ hcoerc.2.2.2)
    exact ⟨Real.exp_le_exp.mpr hx.1, Real.exp_le_exp.mpr hx.2,
      Real.exp_le_exp.mpr hy.1, Real.exp_le_exp.mpr hy.2⟩

/-- Target 07 (§5.1–§5.2 part 1, Theorem 1.4 parts 1 & 2): Original pairwise SMC exact
Laplace density identity Eq. (5.1), known-clock 2D ODE uniqueness Eq. (5.2) on the positive
quadrant, conservation and strict coercivity of `ℰ̃(x, y) = x + e^{-x} + y + e^{-y}`, and
global existence of the smooth periodic unknown-clock conserved-orbit family `(a_c, κ_c = c)`
collapsing onto `m_c(0) = 1`, `V_c^{SMC}(0, r) = (2r + 1)⁻¹` for every `c > 0`. -/
theorem t07_smc_known_clock_uniqueness_and_conserved_orbit :
    (∀ (a m V : ℝ → ℝ) (amin amax δ r B : ℝ),
      0 ≤ δ → 0 ≤ r →
      ContinuousOn a (Set.Ici 0) → ContinuousOn m (Set.Ici 0) → ContinuousOn V (Set.Ici 0) →
      IsBoundedPos a amin amax →
      (∀ t : ℝ, 0 ≤ t → |m t| ≤ B ∧ |V t| ≤ B) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt V ((a t + 2 * r + 2 * δ) * V t - a t * (m t) ^ 2) t) →
      V 0 = ∫ s in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * r * s)) *
          (Real.exp (-(∫ u in (0 : ℝ)..s, a u)) * Real.exp (-(2 * δ * s)) * a s * (m s) ^ 2)) ∧
    (∀ r : ℝ, 0 ≤ r →
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * r * s)) * Real.exp (-s) = 1 / (2 * r + 1)) ∧
    (∀ (f_smc P₁ q₁ P₂ q₂ : ℝ → ℝ) (κ δ Pmin Pmax qmin qmax T : ℝ),
      0 < κ → 0 ≤ δ → 0 < Pmin → 0 < qmin → 0 ≤ T →
      ContinuousOn f_smc (Set.Icc 0 T) →
      SatisfiesSMCKnownODE κ δ f_smc P₁ q₁ →
      SatisfiesSMCKnownODE κ δ f_smc P₂ q₂ →
      P₁ 0 = P₂ 0 → q₁ 0 = q₂ 0 →
      (∀ s ∈ Set.Icc 0 T,
        Pmin ≤ P₁ s ∧ P₁ s ≤ Pmax ∧ Pmin ≤ P₂ s ∧ P₂ s ≤ Pmax ∧
        qmin ≤ q₁ s ∧ q₁ s ≤ qmax ∧ qmin ≤ q₂ s ∧ q₂ s ≤ qmax) →
      ∀ s ∈ Set.Icc 0 T, P₁ s = P₂ s ∧ q₁ s = q₂ s) ∧
    (∀ (X v : ℝ → ℝ),
      SatisfiesLVSystem X v → (∀ t : ℝ, 0 < X t ∧ 0 < v t) →
      ∀ t : ℝ, smcEnergy (X t) (v t) = smcEnergy (X 0) (v 0)) ∧
    (∀ x y : ℝ,
      2 ≤ smcLogEnergy x y ∧
      (smcLogEnergy x y = 2 ↔ x = 0 ∧ y = 0) ∧
      |x| ≤ smcLogEnergy x y ∧ |y| ≤ smcLogEnergy x y) ∧
    (∀ c : ℝ, 0 < c →
      ∃ X v : ℝ → ℝ,
        SatisfiesLVSystem X v ∧ X 0 = c ∧ v 0 = c ∧
        (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, lo ≤ X t ∧ X t ≤ hi ∧ lo ≤ v t ∧ v t ≤ hi) ∧
        let a : ℝ → ℝ := fun t => v t / X t
        let p : ℝ → ℝ := fun t => X t * v t * Real.exp (-t) / c ^ 2
        let m : ℝ → ℝ := fun t => c / v t
        p 0 = 1 ∧ m 0 = 1 ∧ HasDerivAt a (2 * (c - 1)) 0 ∧
        (∀ t : ℝ, HasDerivAt p (-(a t) * p t) t ∧ HasDerivAt m (a t * m t - c) t) ∧
        (∀ t : ℝ, p t * a t * (m t) ^ 2 = Real.exp (-t)) ∧
        (∀ r : ℝ, 0 ≤ r →
          ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * r * t)) * (p t * a t * (m t) ^ 2) =
            1 / (2 * r + 1))) := by
  refine ⟨smc_laplace_density_identity, smc_baseline_laplace, smc_known_ode_unique,
    smc_energy_conserved, smc_log_energy_coercive, ?_⟩
  intro c hc
  obtain ⟨X, v, hLV, hX0, hv0, lo, hi, hlo, hbd⟩ := lv_global_orbit_exists c hc
  have hpos : ∀ t : ℝ, 0 < X t ∧ 0 < v t := fun t =>
    ⟨lt_of_lt_of_le hlo (hbd t).1, lt_of_lt_of_le hlo (hbd t).2.2.1⟩
  refine ⟨X, v, hLV, hX0, hv0, ⟨lo, hi, hlo, hbd⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hX0, hv0, neg_zero, Real.exp_zero, mul_one]
    field_simp [ne_of_gt hc]
  · dsimp only
    rw [hv0, div_self (ne_of_gt hc)]
  · have hd := (hLV 0).2.fun_div (hLV 0).1 (by rw [hX0]; exact ne_of_gt hc)
    convert hd using 1
    rw [hX0, hv0]
    field_simp [ne_of_gt hc]
    ring
  · intro t
    have hX := (hLV t).1
    have hv := (hLV t).2
    have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
    have hvne : v t ≠ 0 := ne_of_gt (hpos t).2
    have hcne : c ≠ 0 := ne_of_gt hc
    refine ⟨?_, ?_⟩
    · have hexp : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id' t).fun_neg.exp
      have hd := ((hX.fun_mul hv).fun_mul hexp).div_const (c ^ 2)
      convert hd using 1
      field_simp [hXne, hcne]
      ring
    · have hd := (hasDerivAt_const t c).fun_div hv hvne
      convert hd using 1
      field_simp [hXne, hvne]
      ring
  · intro t
    have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
    have hvne : v t ≠ 0 := ne_of_gt (hpos t).2
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp [hXne, hvne, hcne]
  · intro r hr
    have hident : ∀ t : ℝ,
        Real.exp (-(2 * r * t)) * (X t * v t * Real.exp (-t) / c ^ 2 * (v t / X t) * (c / v t) ^ 2) =
          Real.exp (-(2 * r * t)) * Real.exp (-t) := by
      intro t
      have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
      have hvne : v t ≠ 0 := ne_of_gt (hpos t).2
      have hcne : c ≠ 0 := ne_of_gt hc
      field_simp [hXne, hvne, hcne]
    simp_rw [hident]
    exact smc_baseline_laplace r hr

end TwoLocusContrasts
