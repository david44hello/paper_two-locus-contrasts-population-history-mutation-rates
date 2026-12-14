-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic
public import TwoLocusContrasts.Theorems.T02_LaplaceMomentUniquenessAndTwoDiploidCausalInverse

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### Part 1: Boundary Slope Identity `∂_x w₁(t, 0) = a(t) w₂(t, 0)` (Lemma 3.1) -/

private lemma boundary_slope_identity (a δ : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℝ)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hδ_cont : ContinuousOn δ (Set.Ici 0))
    (hw₂_cont : ContinuousOn (fun p : ℝ × ℝ => w₂ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hw₁_eq : ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
      w₁ t x = ∫ u in (0 : ℝ)..x, expFactor a δ 5 t u * a (t + u) * w₂ (t + u) (x - u))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (w₁ t) (a t * w₂ t 0) (Set.Ici 0) 0 := by
  have hw₁0 : w₁ t 0 = 0 := by rw [hw₁_eq t 0 ht le_rfl]; simp
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let E : ℝ → ℝ := fun u => expFactor a δ 5 t u
  have hE_cont : ContinuousOn E (Set.Ici 0) := by
    have hprim : ContinuousOn (fun u => ∫ v in t..(t + u), (5 * a v + 2 * δ v)) (Set.Ici 0) := by
      have hInt : ∀ u : ℝ, 0 ≤ u → IntervalIntegrable (fun v => 5 * a v + 2 * δ v) volume t (t + u) := by
        intro u hu
        have hsub : Set.Icc t (t + u) ⊆ Set.Ici 0 := fun v hv => le_trans ht hv.1
        exact ((continuousOn_const.mul (ha_cont.mono hsub)).add
          (continuousOn_const.mul (hδ_cont.mono hsub))).intervalIntegrable_of_Icc (by linarith)
      intro u hu
      have hu0 : 0 ≤ u := hu
      have h1 : ContinuousOn (fun y => ∫ v in t..y, (5 * a v + 2 * δ v)) (Set.Icc t (t + u + 1)) := by
        have hIntT : IntegrableOn (fun v => 5 * a v + 2 * δ v) (Set.uIcc t (t + u + 1)) volume := by
          rw [Set.uIcc_of_le (by linarith : t ≤ t + u + 1)]
          have hsub : Set.Icc t (t + u + 1) ⊆ Set.Ici 0 := fun v hv => le_trans ht hv.1
          exact ((continuousOn_const.mul (ha_cont.mono hsub)).add
            (continuousOn_const.mul (hδ_cont.mono hsub))).integrableOn_Icc
        have h := intervalIntegral.continuousOn_primitive_interval hIntT
        rwa [Set.uIcc_of_le (by linarith : t ≤ t + u + 1)] at h
      have hcomp : ContinuousWithinAt (fun y => ∫ v in t..y, (5 * a v + 2 * δ v))
          (Set.Icc t (t + u + 1)) (t + u) := h1 (t + u) ⟨by linarith, by linarith⟩
      have hshift : ContinuousWithinAt (fun z : ℝ => t + z) (Set.Ici 0) u :=
        (continuous_const.add continuous_id).continuousWithinAt
      have hmaps : Set.MapsTo (fun z : ℝ => t + z) (Set.Icc 0 (u + 1)) (Set.Icc t (t + u + 1)) :=
        fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hnhds : Set.Icc (0 : ℝ) (u + 1) ∈ nhdsWithin u (Set.Ici 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio (u + 1), isOpen_Iio, lt_add_one u, fun z hz => ⟨hz.2, le_of_lt hz.1⟩⟩
      exact (hcomp.comp (hshift.mono_left (nhdsWithin_mono u (fun z hz => hz.1))) hmaps).mono_of_mem_nhdsWithin hnhds
    exact Real.continuous_exp.comp_continuousOn hprim.neg
  -- Joint continuity of g(x, u) = E u * a (t + u) * w₂ (t + u) (x - u) at (0, 0) on {(x, u) | 0 ≤ u ∧ u ≤ x}
  let S : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1}
  let g : ℝ × ℝ → ℝ := fun p => E p.2 * a (t + p.2) * w₂ (t + p.2) (p.1 - p.2)
  have hg_cont : ContinuousWithinAt g S (0, 0) := by
    have hE0 : ContinuousWithinAt (fun p : ℝ × ℝ => E p.2) S (0, 0) :=
      ContinuousWithinAt.comp (g := E) (f := Prod.snd)
        (hE_cont 0 Set.self_mem_Ici) continuous_snd.continuousWithinAt (fun p hp => hp.1)
    have ha0 : ContinuousWithinAt (fun p : ℝ × ℝ => a (t + p.2)) S (0, 0) :=
      ContinuousWithinAt.comp (g := a) (f := fun p : ℝ × ℝ => t + p.2)
        (ha_cont (t + (0 : ℝ)) (add_nonneg ht le_rfl))
        (continuous_const.add continuous_snd).continuousWithinAt
        (fun p hp => add_nonneg ht hp.1)
    have hw0 : ContinuousWithinAt (fun p : ℝ × ℝ => w₂ (t + p.2) (p.1 - p.2)) S (0, 0) := by
      have hmap : ContinuousWithinAt (fun p : ℝ × ℝ => (t + p.2, p.1 - p.2)) S (0, 0) :=
        ((continuous_const.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)).continuousWithinAt
      refine ContinuousWithinAt.comp (g := fun q : ℝ × ℝ => w₂ q.1 q.2)
        (f := fun p : ℝ × ℝ => (t + p.2, p.1 - p.2))
        (hw₂_cont (t + 0, 0 - 0) ⟨add_nonneg ht le_rfl, by norm_num⟩) hmap ?_
      intro p hp
      exact ⟨add_nonneg ht hp.1, sub_nonneg.mpr hp.2⟩
    exact (hE0.mul ha0).mul hw0
  have hg00 : g (0, 0) = a t * w₂ t 0 := by
    simp [g, E, expFactor]
  rw [Metric.continuousWithinAt_iff] at hg_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hg_cont (ε / 2) (by linarith)
  refine ⟨δ₀, hδ₀_pos, fun x hx hdist => ?_⟩
  have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm (Set.mem_singleton_iff.not.mp hx.2))
  have hx_lt : x < δ₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist; exact hdist
  rw [Real.dist_eq, slope_def_field, sub_zero, hw₁0, sub_zero, hw₁_eq t x ht (le_of_lt hx_pos)]
  have hint_g : IntervalIntegrable (fun u => g (x, u)) volume 0 x := by
    have hc : ContinuousOn (fun u => g (x, u)) (Set.Icc 0 x) := by
      have h1 : ContinuousOn (fun u => E u) (Set.Icc 0 x) := hE_cont.mono (fun u hu => hu.1)
      have h2 : ContinuousOn (fun u => a (t + u)) (Set.Icc 0 x) :=
        ha_cont.comp (continuousOn_const.add continuousOn_id) (fun u hu => add_nonneg ht hu.1)
      have h3 : ContinuousOn (fun u => w₂ (t + u) (x - u)) (Set.Icc 0 x) :=
        hw₂_cont.comp ((continuousOn_const.add continuousOn_id).prodMk
          (continuousOn_const.sub continuousOn_id))
          (fun u hu => ⟨add_nonneg ht hu.1, sub_nonneg.mpr hu.2⟩)
      exact (h1.mul h2).mul h3
    exact hc.intervalIntegrable_of_Icc (le_of_lt hx_pos)
  have hrew : (∫ u in (0 : ℝ)..x, g (x, u)) / x - a t * w₂ t 0 =
      (∫ u in (0 : ℝ)..x, (g (x, u) - a t * w₂ t 0)) / x := by
    rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [ne_of_gt hx_pos]
  rw [hrew, abs_div, abs_of_pos hx_pos]
  have hle_int : |∫ u in (0 : ℝ)..x, (g (x, u) - a t * w₂ t 0)| ≤
      ∫ _ in (0 : ℝ)..x, (ε / 2) := by
    have h1 : |∫ u in (0 : ℝ)..x, (g (x, u) - a t * w₂ t 0)| ≤
        ∫ u in (0 : ℝ)..x, |g (x, u) - a t * w₂ t 0| :=
      intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)
    refine h1.trans (intervalIntegral.integral_mono_on (le_of_lt hx_pos)
      (hint_g.sub intervalIntegrable_const).abs intervalIntegrable_const (fun u hu => ?_))
    have hmem : (x, u) ∈ S := ⟨hu.1, hu.2⟩
    have hpd : dist (x, u) (0, 0) < δ₀ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
        abs_of_pos hx_pos, abs_of_nonneg hu.1]
      exact max_lt hx_lt (lt_of_le_of_lt hu.2 hx_lt)
    have hspec := hδ₀ hmem hpd
    rw [Real.dist_eq, hg00] at hspec
    exact le_of_lt hspec
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_int
  have hdiv_le : |∫ u in (0 : ℝ)..x, (g (x, u) - a t * w₂ t 0)| / x ≤ ε / 2 := by
    rw [div_le_iff₀ hx_pos]; linarith
  linarith

/-! ### Part 2: Scalar Gauge Cancellation `U = Z² w` -/

private lemma hasDerivWithinAt_Z (δ : ℝ → ℝ) (hδ_cont : ContinuousOn δ (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Real.exp (-(∫ v in (0 : ℝ)..s, δ v)))
      (-(δ t) * Real.exp (-(∫ v in (0 : ℝ)..t, δ v))) (Set.Ici 0) t := by
  have hInt : IntervalIntegrable δ volume 0 t :=
    (hδ_cont.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc ht
  have hI_Ici : HasDerivWithinAt (fun s => ∫ v in (0 : ℝ)..s, δ v) (δ t) (Set.Ici 0) t := by
    by_cases ht0 : t = 0
    · subst ht0
      rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hcont0 := hδ_cont 0 Set.self_mem_Ici
      rw [Metric.continuousWithinAt_iff] at hcont0
      obtain ⟨d, hd_pos, hd⟩ := hcont0 (ε / 2) (by linarith)
      refine ⟨d, hd_pos, fun x hx hdist => ?_⟩
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm (Set.mem_singleton_iff.not.mp hx.2))
      have hx_lt : x < d := by rwa [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
      have hInt_x : IntervalIntegrable δ volume 0 x :=
        (hδ_cont.mono (fun v hv => hv.1)).intervalIntegrable_of_Icc (le_of_lt hx_pos)
      rw [Real.dist_eq, slope_def_field, sub_zero, intervalIntegral.integral_same, sub_zero]
      have hrew : (∫ v in (0 : ℝ)..x, δ v) / x - δ 0 = (∫ v in (0 : ℝ)..x, (δ v - δ 0)) / x := by
        rw [intervalIntegral.integral_sub hInt_x intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        field_simp [ne_of_gt hx_pos]
      rw [hrew, abs_div, abs_of_pos hx_pos]
      have hle : |∫ v in (0 : ℝ)..x, (δ v - δ 0)| ≤ (ε / 2) * x := by
        refine (intervalIntegral.abs_integral_le_integral_abs (le_of_lt hx_pos)).trans ?_
        have hmono : ∫ v in (0 : ℝ)..x, |δ v - δ 0| ≤ ∫ _ in (0 : ℝ)..x, (ε / 2) := by
          refine intervalIntegral.integral_mono_on (le_of_lt hx_pos)
            (hInt_x.sub intervalIntegrable_const).abs intervalIntegrable_const (fun v hv => ?_)
          have hdv : dist v 0 < d := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]; exact lt_of_le_of_lt hv.2 hx_lt
          have hspec := hd hv.1 hdv
          rw [Real.dist_eq] at hspec; exact le_of_lt hspec
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
        linarith
      have : |∫ v in (0 : ℝ)..x, (δ v - δ 0)| / x ≤ ε / 2 := (div_le_iff₀ hx_pos).mpr hle
      linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hmeas : StronglyMeasurableAtFilter δ (nhds t) volume :=
        (hδ_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos
      have hc : ContinuousAt δ t := hδ_cont.continuousAt (Ici_mem_nhds ht_pos)
      exact (intervalIntegral.integral_hasDerivAt_right hInt hmeas hc).hasDerivWithinAt
  have hneg : HasDerivWithinAt (fun s => -(∫ v in (0 : ℝ)..s, δ v)) (-(δ t)) (Set.Ici 0) t :=
    hI_Ici.neg
  have hexp := hneg.exp
  convert hexp using 1
  ring

private lemma gauge_cancellation (a δ : ℝ → ℝ) (w : Fin 3 → ℝ → ℝ → ℝ)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (hδ_cont : ContinuousOn δ (Set.Ici 0))
    (hw_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hw_tr : SatisfiesInwardTransport a δ w) :
    let Z : ℝ → ℝ := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, δ s))
    let U : Fin 3 → ℝ → ℝ → ℝ := fun i t x => (Z t) ^ 2 * w i t x
    Z 0 = 1 ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt Z (-(δ t) * Z t) (Set.Ici 0) t) ∧
    SatisfiesGaugeTransport a U := by
  intro Z U
  refine ⟨by simp [Z], hasDerivWithinAt_Z δ hδ_cont, ?_⟩
  intro i t x ht hx
  by_cases ht0 : t = 0
  · subst ht0; simp [U, Z]
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  set y : ℝ := x + speedVal i * t
  have hsp_nn : 0 ≤ speedVal i := by fin_cases i <;> norm_num [speedVal]
  let g : ℝ → ℝ := fun s => w i s (y - speedVal i * s)
  let h : ℝ → ℝ := fun s => -(a s * ∑ j : Fin 3, matB i j * w j s (y - speedVal i * s))
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hmap : ContinuousOn (fun s : ℝ => (s, y - speedVal i * s)) (Set.Icc 0 t) :=
      Continuous.continuousOn (by fun_prop)
    have hmapsTo : Set.MapsTo (fun s : ℝ => (s, y - speedVal i * s))
        (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) := fun s hs =>
      ⟨hs.1, by change 0 ≤ y - speedVal i * s; dsimp [y]; nlinarith [hs.2]⟩
    exact (hw_cont i).comp hmap hmapsTo
  have hh_cont : ContinuousOn h (Set.Icc 0 t) := by
    have hmap : ContinuousOn (fun s : ℝ => (s, y - speedVal i * s)) (Set.Icc 0 t) :=
      Continuous.continuousOn (by fun_prop)
    have hmapsTo : Set.MapsTo (fun s : ℝ => (s, y - speedVal i * s))
        (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) := fun s hs =>
      ⟨hs.1, by change 0 ≤ y - speedVal i * s; dsimp [y]; nlinarith [hs.2]⟩
    refine ((ha_cont.mono (fun s hs => hs.1)).mul ?_).neg
    exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((hw_cont j).comp hmap hmapsTo))
  have hphi_cont : ContinuousOn (fun s => 2 * δ s * g s + h s) (Set.Icc 0 t) :=
    ((continuousOn_const.mul (hδ_cont.mono (fun s hs => hs.1))).mul hg_cont).add hh_cont
  -- Along characteristic: for τ ∈ [0, t], g τ = g 0 + ∫_0^τ (2 δ s g s + h s) ds
  have hg_int_eq : ∀ τ ∈ Set.Icc 0 t, g τ = g 0 + ∫ s in (0 : ℝ)..τ, (2 * δ s * g s + h s) := by
    intro τ hτ
    have harg : 0 ≤ y - speedVal i * τ := by dsimp [y]; nlinarith [hτ.2]
    have htr := hw_tr i τ (y - speedVal i * τ) hτ.1 harg
    have hshift0 : y - speedVal i * τ + speedVal i * τ = y := by ring
    have hshift : ∀ s : ℝ, y - speedVal i * τ + speedVal i * (τ - s) = y - speedVal i * s := by
      intro s; ring
    dsimp [g, h]
    rw [htr, hshift0]
    simp only [mul_zero, sub_zero, hshift]
    congr 1
  have hZ_cont : ContinuousOn Z (Set.Icc 0 t) :=
    fun s hs => (hasDerivWithinAt_Z δ hδ_cont s hs.1).continuousWithinAt.mono (fun v hv => hv.1)
  have hZ2g_cont : ContinuousOn (fun s => (Z s) ^ 2 * g s) (Set.Icc 0 t) :=
    (hZ_cont.pow 2).mul hg_cont
  -- On (0, t), derivative of (Z τ)^2 * g τ is (Z τ)^2 * h τ
  have hZ2g_deriv : ∀ τ ∈ Set.Ioo 0 t,
      HasDerivAt (fun s => (Z s) ^ 2 * g s) ((Z τ) ^ 2 * h τ) τ := by
    intro τ hτ
    have hnhds : Set.Icc 0 t ∈ nhds τ := Icc_mem_nhds hτ.1 hτ.2
    have hg_d : HasDerivAt g (2 * δ τ * g τ + h τ) τ := by
      have hInt_τ : IntervalIntegrable (fun s => 2 * δ s * g s + h s) volume 0 τ :=
        (hphi_cont.mono (Set.Icc_subset_Icc_right (le_of_lt hτ.2))).intervalIntegrable_of_Icc (le_of_lt hτ.1)
      have hc_at : ContinuousAt (fun s => 2 * δ s * g s + h s) τ := hphi_cont.continuousAt hnhds
      have hd_prim : HasDerivAt (fun u => g 0 + ∫ s in (0 : ℝ)..u, (2 * δ s * g s + h s))
          (2 * δ τ * g τ + h τ) τ :=
        (intervalIntegral.integral_hasDerivAt_right hInt_τ
          ((hphi_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ) hc_at).const_add (g 0)
      exact hd_prim.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds (fun u hu => hg_int_eq u hu))
    have hZ_d : HasDerivAt Z (-(δ τ) * Z τ) τ :=
      (hasDerivWithinAt_Z δ hδ_cont τ (le_of_lt hτ.1)).hasDerivAt (Ici_mem_nhds hτ.1)
    have hZ2_d : HasDerivAt (fun s => (Z s) ^ 2) (-(2 * δ τ) * (Z τ) ^ 2) τ := by
      have hp := hZ_d.pow 2
      convert hp using 1; ring
    have hmul := hZ2_d.mul hg_d
    convert hmul using 1
    ring
  have hint_Z2h : IntervalIntegrable (fun s => (Z s) ^ 2 * h s) volume 0 t :=
    ((hZ_cont.pow 2).mul hh_cont).intervalIntegrable_of_Icc ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hZ2g_cont hZ2g_deriv hint_Z2h
  have hval_t : (Z t) ^ 2 * g t = U i t x := by
    simp [U, g, y]
  have hval_0 : (Z 0) ^ 2 * g 0 = U i 0 (x + speedVal i * t) := by
    simp [U, g, y]
  have hint_eq : ∫ s in (0 : ℝ)..t, (Z s) ^ 2 * h s =
      -(∫ s in (0 : ℝ)..t, a s * ∑ j : Fin 3, matB i j * U j s (x + speedVal i * (t - s))) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    have hshift : y - speedVal i * s = x + speedVal i * (t - s) := by dsimp [y]; ring
    dsimp [h, U]
    rw [hshift]
    simp only [Fin.sum_univ_three]
    ring
  linarith

/-! ### Part 3: Six-Field `(U, J)` Causal Uniqueness -/

private lemma continuousOn_sSup_unit_t03 {f : ℝ → ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Set.Icc 0 T ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun t => sSup ((fun u => f t u) '' Set.Icc (0 : ℝ) 1)) (Set.Icc 0 T) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr zero_le_one
  have hcont_t : ContinuousOn (fun u => f t u) (Set.Icc 0 1) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨ht, hu⟩)
  have hcont_t' : ContinuousOn (fun u => f t' u) (Set.Icc 0 1) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨ht', hu⟩)
  obtain ⟨u₁, hu₁_mem, hu₁_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_t
  obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont_t'
  have hs1 : sSup ((fun u => f t u) '' Set.Icc (0 : ℝ) 1) = f t u₁ :=
    IsGreatest.csSup_eq ⟨⟨u₁, hu₁_mem, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hu₁_max hu⟩
  have hs2 : sSup ((fun u => f t' u) '' Set.Icc (0 : ℝ) 1) = f t' u₂ :=
    IsGreatest.csSup_eq ⟨⟨u₂, hu₂_mem, rfl⟩, by rintro _ ⟨u, hu, rfl⟩; exact hu₂_max hu⟩
  have hclose : ∀ u ∈ Set.Icc (0 : ℝ) 1, |f t' u - f t u| < ε / 2 := by
    intro u hu
    have hpd : dist (t', u) (t, u) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have hspec := hδ (t', u) ⟨ht', hu⟩ (t, u) ⟨ht, hu⟩ hpd
    rwa [Real.dist_eq] at hspec
  rw [Real.dist_eq, hs1, hs2, abs_lt]
  have h1 := hclose u₁ hu₁_mem
  have h2 := hclose u₂ hu₂_mem
  have hle1 : f t u₂ ≤ f t u₁ := hu₁_max hu₂_mem
  have hle2 : f t' u₁ ≤ f t' u₂ := hu₂_max hu₁_mem
  rw [abs_lt] at h1 h2
  constructor <;> linarith

private lemma six_field_uniqueness
    (a₁ a₂ : ℝ → ℝ) (U₁ U₂ J₁ J₂ : Fin 3 → ℝ → ℝ → ℝ)
    (amin amax umin B T : ℝ)
    (humin : 0 < umin) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (ha₁_cont : ContinuousOn a₁ (Set.Ici 0)) (ha₂_cont : ContinuousOn a₂ (Set.Ici 0))
    (ha₁ : IsBoundedPos a₁ amin amax) (_ha₂ : IsBoundedPos a₂ amin amax)
    (hU₁_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => U₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hU₂_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => U₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hJ₁_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => J₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hJ₂_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => J₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (h_bdd : ∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
      |U₁ i t x| ≤ B ∧ |U₂ i t x| ≤ B ∧ |J₁ i t x| ≤ B ∧ |J₂ i t x| ≤ B)
    (hU₁_tr : SatisfiesGaugeTransport a₁ U₁) (hU₂_tr : SatisfiesGaugeTransport a₂ U₂)
    (hJ₁_tr : SatisfiesGaugeTransport a₁ J₁) (hJ₂_tr : SatisfiesGaugeTransport a₂ J₂)
    (hclos : ∀ t ∈ Set.Icc 0 T,
      umin ≤ U₁ 2 t 0 ∧ umin ≤ U₂ 2 t 0 ∧
      J₁ 1 t 0 = a₁ t * U₁ 2 t 0 ∧ J₂ 1 t 0 = a₂ t * U₂ 2 t 0)
    (hinit : ∀ i : Fin 3, ∀ x ∈ Set.Icc 0 (2 * T), U₁ i 0 x = U₂ i 0 x ∧ J₁ i 0 x = J₂ i 0 x) :
    ∀ t ∈ Set.Icc 0 T, a₁ t = a₂ t := by
  obtain ⟨hamin_pos, _, ha₁_bnd⟩ := ha₁
  set La : ℝ := 1 / umin + B / umin ^ 2 + 1
  have hLa_pos : 0 < La := by positivity
  have ha_lip : ∀ s ∈ Set.Icc 0 T,
      |a₁ s - a₂ s| ≤ La * (|J₁ 1 s 0 - J₂ 1 s 0| + |U₁ 2 s 0 - U₂ 2 s 0|) := by
    intro s hs
    obtain ⟨hu1, hu2, hc1, hc2⟩ := hclos s hs
    have hu1_pos : 0 < U₁ 2 s 0 := lt_of_lt_of_le humin hu1
    have hu2_pos : 0 < U₂ 2 s 0 := lt_of_lt_of_le humin hu2
    have ha1_eq : a₁ s = J₁ 1 s 0 / U₁ 2 s 0 := by field_simp [ne_of_gt hu1_pos]; linarith
    have ha2_eq : a₂ s = J₂ 1 s 0 / U₂ 2 s 0 := by field_simp [ne_of_gt hu2_pos]; linarith
    rw [ha1_eq, ha2_eq]
    have hdiff : J₁ 1 s 0 / U₁ 2 s 0 - J₂ 1 s 0 / U₂ 2 s 0 =
        (J₁ 1 s 0 - J₂ 1 s 0) / U₁ 2 s 0 +
          J₂ 1 s 0 * (U₂ 2 s 0 - U₁ 2 s 0) / (U₁ 2 s 0 * U₂ 2 s 0) := by
      field_simp [ne_of_gt hu1_pos, ne_of_gt hu2_pos]; ring
    rw [hdiff]
    have htri := abs_add_le ((J₁ 1 s 0 - J₂ 1 s 0) / U₁ 2 s 0)
      (J₂ 1 s 0 * (U₂ 2 s 0 - U₁ 2 s 0) / (U₁ 2 s 0 * U₂ 2 s 0))
    have ht1 : |(J₁ 1 s 0 - J₂ 1 s 0) / U₁ 2 s 0| ≤ (1 / umin) * |J₁ 1 s 0 - J₂ 1 s 0| := by
      rw [abs_div, abs_of_pos hu1_pos, div_eq_mul_inv, one_div, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ humin hu1) (abs_nonneg _)
    have ht2 : |J₂ 1 s 0 * (U₂ 2 s 0 - U₁ 2 s 0) / (U₁ 2 s 0 * U₂ 2 s 0)| ≤
        (B / umin ^ 2) * |U₁ 2 s 0 - U₂ 2 s 0| := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hu1_pos hu2_pos), abs_sub_comm (U₂ 2 s 0)]
      have hden : umin ^ 2 ≤ U₁ 2 s 0 * U₂ 2 s 0 := by
        rw [sq]; exact mul_le_mul hu1 hu2 (le_of_lt humin) (le_of_lt hu1_pos)
      have hfrac : |J₂ 1 s 0| / (U₁ 2 s 0 * U₂ 2 s 0) ≤ B / umin ^ 2 :=
        div_le_div₀ hB (h_bdd 1 s 0 hs.1 le_rfl).2.2.2 (by positivity) hden
      calc |J₂ 1 s 0| * |U₁ 2 s 0 - U₂ 2 s 0| / (U₁ 2 s 0 * U₂ 2 s 0)
          = (|J₂ 1 s 0| / (U₁ 2 s 0 * U₂ 2 s 0)) * |U₁ 2 s 0 - U₂ 2 s 0| := by ring
        _ ≤ (B / umin ^ 2) * |U₁ 2 s 0 - U₂ 2 s 0| :=
          mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
    have h1 : 1 / umin ≤ La := by
      dsimp [La]; have : 0 ≤ B / umin ^ 2 := by positivity
      linarith
    have h2 : B / umin ^ 2 ≤ La := by
      dsimp [La]; have : 0 ≤ 1 / umin := by positivity
      linarith
    nlinarith [abs_nonneg (J₁ 1 s 0 - J₂ 1 s 0), abs_nonneg (U₁ 2 s 0 - U₂ 2 s 0)]
  let DU : Fin 3 → ℝ → ℝ := fun i t =>
    sSup ((fun u => |U₁ i t (2 * (T - t) * u) - U₂ i t (2 * (T - t) * u)|) '' Set.Icc (0 : ℝ) 1)
  let DJ : Fin 3 → ℝ → ℝ := fun i t =>
    sSup ((fun u => |J₁ i t (2 * (T - t) * u) - J₂ i t (2 * (T - t) * u)|) '' Set.Icc (0 : ℝ) 1)
  let Φ : ℝ → ℝ := fun t => (∑ i : Fin 3, DU i t) + ∑ i : Fin 3, DJ i t
  have hDU_cont : ∀ i : Fin 3, ContinuousOn (DU i) (Set.Icc 0 T) := by
    intro i; refine continuousOn_sSup_unit_t03 hT ?_
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
    have hmapsTo : Set.MapsTo (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      fun p hp => ⟨hp.1.1, mul_nonneg (mul_nonneg (by norm_num) (by linarith [hp.1.2])) hp.2.1⟩
    exact ((hU₁_cont i).comp hmap hmapsTo).sub ((hU₂_cont i).comp hmap hmapsTo) |>.abs
  have hDJ_cont : ∀ i : Fin 3, ContinuousOn (DJ i) (Set.Icc 0 T) := by
    intro i; refine continuousOn_sSup_unit_t03 hT ?_
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
    have hmapsTo : Set.MapsTo (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
      fun p hp => ⟨hp.1.1, mul_nonneg (mul_nonneg (by norm_num) (by linarith [hp.1.2])) hp.2.1⟩
    exact ((hJ₁_cont i).comp hmap hmapsTo).sub ((hJ₂_cont i).comp hmap hmapsTo) |>.abs
  have hsup_le : ∀ (V₁ V₂ : Fin 3 → ℝ → ℝ → ℝ)
      (hV₁ : ∀ i, ContinuousOn (fun p : ℝ × ℝ => V₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
      (hV₂ : ∀ i, ContinuousOn (fun p : ℝ × ℝ => V₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
      (i : Fin 3) (t x : ℝ), t ∈ Set.Icc 0 T → 0 ≤ x → x ≤ 2 * (T - t) →
      |V₁ i t x - V₂ i t x| ≤
        sSup ((fun u => |V₁ i t (2 * (T - t) * u) - V₂ i t (2 * (T - t) * u)|) '' Set.Icc (0 : ℝ) 1) := by
    intro V₁ V₂ hV₁ hV₂ i t x ht hx0 hxle
    have hcont_u : ContinuousOn (fun u => |V₁ i t (2 * (T - t) * u) - V₂ i t (2 * (T - t) * u)|)
        (Set.Icc 0 1) := by
      have hmap : ContinuousOn (fun u : ℝ => (t, 2 * (T - t) * u)) (Set.Icc 0 1) :=
        Continuous.continuousOn (by fun_prop)
      have hmapsTo : Set.MapsTo (fun u : ℝ => (t, 2 * (T - t) * u))
          (Set.Icc 0 1) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        fun u hu => ⟨ht.1, mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) hu.1⟩
      exact ((hV₁ i).comp hmap hmapsTo).sub ((hV₂ i).comp hmap hmapsTo) |>.abs
    have hbdd : BddAbove ((fun u => |V₁ i t (2 * (T - t) * u) - V₂ i t (2 * (T - t) * u)|) ''
        Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hcont_u).bddAbove
    by_cases hTt : t = T
    · subst hTt
      have hxeq : x = 0 := by linarith
      subst hxeq
      exact le_csSup hbdd ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩
    · have hpos : 0 < 2 * (T - t) := by
        have : t < T := lt_of_le_of_ne ht.2 hTt; linarith
      refine le_csSup hbdd ⟨x / (2 * (T - t)),
        ⟨div_nonneg hx0 (le_of_lt hpos), (div_le_one hpos).mpr hxle⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
  have hDU_le : ∀ i t x, t ∈ Set.Icc 0 T → 0 ≤ x → x ≤ 2 * (T - t) → |U₁ i t x - U₂ i t x| ≤ DU i t :=
    fun i t x ht hx0 hxle => hsup_le U₁ U₂ hU₁_cont hU₂_cont i t x ht hx0 hxle
  have hDJ_le : ∀ i t x, t ∈ Set.Icc 0 T → 0 ≤ x → x ≤ 2 * (T - t) → |J₁ i t x - J₂ i t x| ≤ DJ i t :=
    fun i t x ht hx0 hxle => hsup_le J₁ J₂ hJ₁_cont hJ₂_cont i t x ht hx0 hxle
  have hDU_nn : ∀ i t, t ∈ Set.Icc 0 T → 0 ≤ DU i t :=
    fun i t ht => (abs_nonneg _).trans (hDU_le i t 0 ht le_rfl (by linarith [ht.2]))
  have hDJ_nn : ∀ i t, t ∈ Set.Icc 0 T → 0 ≤ DJ i t :=
    fun i t ht => (abs_nonneg _).trans (hDJ_le i t 0 ht le_rfl (by linarith [ht.2]))
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
    (continuousOn_finsetSum _ (fun i _ => hDU_cont i)).add
      (continuousOn_finsetSum _ (fun i _ => hDJ_cont i))
  have hΦ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ t := fun t ht =>
    add_nonneg (Finset.sum_nonneg (fun i _ => hDU_nn i t ht))
      (Finset.sum_nonneg (fun i _ => hDJ_nn i t ht))
  have ha_le_Φ : ∀ s ∈ Set.Icc 0 T, |a₁ s - a₂ s| ≤ La * Φ s := by
    intro s hs
    refine (ha_lip s hs).trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hLa_pos))
    have h1 := hDJ_le 1 s 0 hs le_rfl (by linarith [hs.2])
    have h2 := hDU_le 2 s 0 hs le_rfl (by linarith [hs.2])
    have h3 : DJ 1 s ≤ ∑ i : Fin 3, DJ i s :=
      Finset.single_le_sum (fun i _ => hDJ_nn i s hs) (Finset.mem_univ 1)
    have h4 : DU 2 s ≤ ∑ i : Fin 3, DU i s :=
      Finset.single_le_sum (fun i _ => hDU_nn i s hs) (Finset.mem_univ 2)
    dsimp [Φ]; linarith
  -- Reusable bound for any gauge-transport pair (V₁, V₂) bounded by B with zero initial diff
  have hgauge_step : ∀ (V₁ V₂ : Fin 3 → ℝ → ℝ → ℝ) (DV : Fin 3 → ℝ → ℝ)
      (hV₁_c : ∀ i, ContinuousOn (fun p : ℝ × ℝ => V₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
      (hV₂_c : ∀ i, ContinuousOn (fun p : ℝ × ℝ => V₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
      (hV_b : ∀ i t x, 0 ≤ t → 0 ≤ x → |V₂ i t x| ≤ B)
      (hV₁_tr : SatisfiesGaugeTransport a₁ V₁) (hV₂_tr : SatisfiesGaugeTransport a₂ V₂)
      (hV_init : ∀ i, ∀ x ∈ Set.Icc 0 (2 * T), V₁ i 0 x = V₂ i 0 x)
      (hDV_def : ∀ i t, DV i t =
        sSup ((fun u => |V₁ i t (2 * (T - t) * u) - V₂ i t (2 * (T - t) * u)|) '' Set.Icc (0 : ℝ) 1))
      (hDV_le_Φ : ∀ s ∈ Set.Icc 0 T, (∑ j : Fin 3, DV j s) ≤ Φ s)
      (i : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc 0 T),
      DV i t ≤ (6 * amax + 18 * B * La) * ∫ s in (0 : ℝ)..t, Φ s := by
    intro V₁ V₂ DV hV₁_c hV₂_c hV_b hV₁_tr hV₂_tr hV_init hDV_def hDV_le_Φ i t ht
    have hint_Φ : IntervalIntegrable Φ volume 0 t :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    rw [hDV_def i t]
    refine csSup_le ⟨|V₁ i t (2 * (T - t) * 0) - V₂ i t (2 * (T - t) * 0)|,
      ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    set x : ℝ := 2 * (T - t) * u
    have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) hu.1
    have hxle : x ≤ 2 * (T - t) := by
      have : 2 * (T - t) * u ≤ 2 * (T - t) * 1 := mul_le_mul_of_nonneg_left hu.2 (by linarith [ht.2])
      linarith
    have hsp_nn : 0 ≤ speedVal i := by fin_cases i <;> norm_num [speedVal]
    have hsp_le : speedVal i ≤ 2 := by fin_cases i <;> norm_num [speedVal]
    have hx0_mem : x + speedVal i * t ∈ Set.Icc 0 (2 * T) := ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
    let g₁ : ℝ → ℝ := fun s => a₁ s * ∑ j : Fin 3, matB i j * V₁ j s (x + speedVal i * (t - s))
    let g₂ : ℝ → ℝ := fun s => a₂ s * ∑ j : Fin 3, matB i j * V₂ j s (x + speedVal i * (t - s))
    have hcont_g1 : ContinuousOn g₁ (Set.Icc 0 t) := by
      have hmap : ContinuousOn (fun s : ℝ => (s, x + speedVal i * (t - s))) (Set.Icc 0 t) :=
        Continuous.continuousOn (by fun_prop)
      have hmapsTo : Set.MapsTo (fun s : ℝ => (s, x + speedVal i * (t - s)))
          (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        fun s hs => ⟨hs.1, add_nonneg hx0 (mul_nonneg hsp_nn (sub_nonneg.mpr hs.2))⟩
      refine (ha₁_cont.mono (fun s hs => hs.1)).mul ?_
      exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((hV₁_c j).comp hmap hmapsTo))
    have hcont_g2 : ContinuousOn g₂ (Set.Icc 0 t) := by
      have hmap : ContinuousOn (fun s : ℝ => (s, x + speedVal i * (t - s))) (Set.Icc 0 t) :=
        Continuous.continuousOn (by fun_prop)
      have hmapsTo : Set.MapsTo (fun s : ℝ => (s, x + speedVal i * (t - s)))
          (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) :=
        fun s hs => ⟨hs.1, add_nonneg hx0 (mul_nonneg hsp_nn (sub_nonneg.mpr hs.2))⟩
      refine (ha₂_cont.mono (fun s hs => hs.1)).mul ?_
      exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((hV₂_c j).comp hmap hmapsTo))
    have hint_g1 : IntervalIntegrable g₁ volume 0 t := hcont_g1.intervalIntegrable_of_Icc ht.1
    have hint_g2 : IntervalIntegrable g₂ volume 0 t := hcont_g2.intervalIntegrable_of_Icc ht.1
    have hdiff : V₁ i t x - V₂ i t x = -(∫ s in (0 : ℝ)..t, (g₁ s - g₂ s)) := by
      rw [hV₁_tr i t x ht.1 hx0, hV₂_tr i t x ht.1 hx0, hV_init i _ hx0_mem,
        intervalIntegral.integral_sub hint_g1 hint_g2]
      ring
    rw [hdiff, abs_neg]
    have hint_abs : |∫ s in (0 : ℝ)..t, (g₁ s - g₂ s)| ≤ ∫ s in (0 : ℝ)..t, |g₁ s - g₂ s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    refine hint_abs.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on ht.1 (hint_g1.sub hint_g2).abs (hint_Φ.const_mul _)
      (fun s hs => ?_)
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
    set y : ℝ := x + speedVal i * (t - s)
    have hy0 : 0 ≤ y := by nlinarith [hs.2]
    have hyle : y ≤ 2 * (T - s) := by nlinarith [hs.2]
    have hB_row : ∀ j : Fin 3, |matB i j| ≤ 6 := by
      intro j; fin_cases i <;> fin_cases j <;> norm_num [matB]
    have hrew : g₁ s - g₂ s =
        a₁ s * (∑ j : Fin 3, matB i j * (V₁ j s y - V₂ j s y)) +
          (a₁ s - a₂ s) * (∑ j : Fin 3, matB i j * V₂ j s y) := by
      dsimp [g₁, g₂, y]; simp only [Fin.sum_univ_three]; ring
    rw [hrew]
    have htri := abs_add_le (a₁ s * ∑ j : Fin 3, matB i j * (V₁ j s y - V₂ j s y))
      ((a₁ s - a₂ s) * ∑ j : Fin 3, matB i j * V₂ j s y)
    have hT1 : |a₁ s * ∑ j : Fin 3, matB i j * (V₁ j s y - V₂ j s y)| ≤ 6 * amax * Φ s := by
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le hamin_pos (ha₁_bnd s hs.1).1)]
      have hsum_le : |∑ j : Fin 3, matB i j * (V₁ j s y - V₂ j s y)| ≤ 6 * Φ s := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∑ j : Fin 3, |matB i j * (V₁ j s y - V₂ j s y)| ≤ ∑ j : Fin 3, 6 * DV j s := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]
          have hle_j : |V₁ j s y - V₂ j s y| ≤ DV j s := by
            rw [hDV_def j s]; exact hsup_le V₁ V₂ hV₁_c hV₂_c j s y hsT hy0 hyle
          exact mul_le_mul (hB_row j) hle_j (abs_nonneg _) (by norm_num)
        rw [← Finset.mul_sum] at hterm
        linarith [hDV_le_Φ s hsT]
      have hmul := mul_le_mul (ha₁_bnd s hs.1).2 hsum_le (abs_nonneg _)
        (le_trans (le_of_lt hamin_pos) ((ha₁_bnd s hs.1).1.trans (ha₁_bnd s hs.1).2))
      linarith
    have hT2 : |(a₁ s - a₂ s) * ∑ j : Fin 3, matB i j * V₂ j s y| ≤ 18 * B * La * Φ s := by
      rw [abs_mul]
      have hsum_v : |∑ j : Fin 3, matB i j * V₂ j s y| ≤ 18 * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∑ j : Fin 3, |matB i j * V₂ j s y| ≤ ∑ _j : Fin 3, 6 * B := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hB_row j) (hV_b j s y hs.1 hy0) (abs_nonneg _) (by norm_num)
        simpa using hterm.trans (le_of_eq (by norm_num; ring))
      have hmul := mul_le_mul (ha_le_Φ s hsT) hsum_v (abs_nonneg _)
        (mul_nonneg (le_of_lt hLa_pos) (hΦ_nn s hsT))
      linarith
    linarith
  set C_lip : ℝ := 6 * (6 * amax + 18 * B * La) + 1
  have hClip_pos : 0 < C_lip := by
    have hamax_pos : 0 < amax := (lt_of_lt_of_le hamin_pos (ha₁_bnd 0 le_rfl).1).trans_le (ha₁_bnd 0 le_rfl).2
    positivity
  have hgron_step : ∀ t ∈ Set.Icc 0 T, Φ t ≤ 0 + C_lip * ∫ s in (0 : ℝ)..t, Φ s := by
    intro t ht
    have hU := fun i => hgauge_step U₁ U₂ DU hU₁_cont hU₂_cont
      (fun j s y hs hy => (h_bdd j s y hs hy).2.1) hU₁_tr hU₂_tr
      (fun j x hx => (hinit j x hx).1) (fun _ _ => rfl)
      (fun s hs => by dsimp [Φ]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hDJ_nn j s hs)])
      i t ht
    have hJ := fun i => hgauge_step J₁ J₂ DJ hJ₁_cont hJ₂_cont
      (fun j s y hs hy => (h_bdd j s y hs hy).2.2.2) hJ₁_tr hJ₂_tr
      (fun j x hx => (hinit j x hx).2) (fun _ _ => rfl)
      (fun s hs => by dsimp [Φ]; linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hDU_nn j s hs)])
      i t ht
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Φ s :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs => hΦ_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)
    have hΦ_eq : Φ t = DU 0 t + DU 1 t + DU 2 t + (DJ 0 t + DJ 1 t + DJ 2 t) := by
      simp [Φ, Fin.sum_univ_three]
    rw [hΦ_eq]
    dsimp [C_lip]
    linarith [hU 0, hU 1, hU 2, hJ 0, hJ 1, hJ 2]
  have hgron := t02_two_diploid_causal_identifiability.1 Φ T C_lip 0 hT (le_of_lt hClip_pos) le_rfl
    hΦ_cont hΦ_nn hgron_step
  intro t ht
  have hΦ0 : Φ t = 0 := le_antisymm (by simpa using hgron t ht) (hΦ_nn t ht)
  have ha0 : |a₁ t - a₂ t| ≤ 0 := by simpa [hΦ0] using ha_le_Φ t ht
  have : |a₁ t - a₂ t| = 0 := le_antisymm ha0 (abs_nonneg _)
  linarith [abs_eq_zero.mp this]

/-! ### Part 4: Joint Recovery of `κ(t)` in Both Observation Models -/

private lemma joint_kappa_recovery (a κ δ m : ℝ → ℝ)
    (ha_cont : ContinuousOn a (Set.Ici 0)) (_hκ_cont : ContinuousOn κ (Set.Ici 0))
    (hδ_cont : ContinuousOn δ (Set.Ici 0)) (hm_cont : ContinuousOn m (Set.Ici 0))
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < a t ∧ 0 < m t)
    (hode : SatisfiesMeanODE a κ δ m) :
    let Z : ℝ → ℝ := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, δ s))
    let R : ℝ → ℝ := fun t => Z t * m t
    let U2 : ℝ → ℝ := fun t => (Z t) ^ 2 * (a t * (m t) ^ 2 / 2)
    (∀ t : ℝ, 0 ≤ t →
      R t = Real.sqrt (2 * U2 t / a t) ∧
      HasDerivWithinAt R (a t * R t - κ t * Z t) (Set.Ici 0) t) ∧
    ((∀ t : ℝ, 0 ≤ t → δ t = 0) →
      ∀ t : ℝ, 0 < t → κ t = a t * R t - deriv R t) ∧
    ((∀ t : ℝ, 0 ≤ t → δ t = κ t) →
      ∀ t : ℝ, 0 < t →
        Z t = 1 + R t - R 0 - ∫ s in (0 : ℝ)..t, a s * R s ∧
        0 < Z t ∧
        κ t = (a t * R t - deriv R t) / Z t) := by
  intro Z R U2
  have hR_main : ∀ t : ℝ, 0 ≤ t →
      R t = Real.sqrt (2 * U2 t / a t) ∧
      HasDerivWithinAt R (a t * R t - κ t * Z t) (Set.Ici 0) t := by
    intro t ht
    obtain ⟨ha_pos, hm_pos⟩ := hpos t ht
    have hZ_pos : 0 < Z t := Real.exp_pos _
    constructor
    · have harg : 2 * U2 t / a t = (R t) ^ 2 := by
        dsimp [U2, R]; field_simp [ne_of_gt ha_pos]
      rw [harg, Real.sqrt_sq (mul_nonneg (le_of_lt hZ_pos) (le_of_lt hm_pos))]
    · have hZ_d := hasDerivWithinAt_Z δ hδ_cont t ht
      have hm_d := (hode t ht).hasDerivWithinAt (s := Set.Ici 0)
      have hmul := hZ_d.mul hm_d
      convert hmul using 1
      dsimp [R]; ring
  refine ⟨hR_main, ?_, ?_⟩
  · -- Linear model: δ ≡ 0
    intro hδ0 t ht
    have hZ1 : Z t = 1 := by
      dsimp [Z]
      have hint : ∫ s in (0 : ℝ)..t, δ s = 0 := by
        have hcongr : ∫ s in (0 : ℝ)..t, δ s = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
          intervalIntegral.integral_congr (fun s hs => by
            rw [Set.uIcc_of_le (le_of_lt ht)] at hs; exact hδ0 s hs.1)
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hint, neg_zero, Real.exp_zero]
    have hR_d : HasDerivAt R (a t * R t - κ t * Z t) t :=
      (hR_main t (le_of_lt ht)).2.hasDerivAt (Ici_mem_nhds ht)
    rw [hR_d.deriv, hZ1, mul_one]
    ring
  · -- Symmetric two-state model: δ ≡ κ
    intro hδκ t ht
    have hZ_pos : 0 < Z t := Real.exp_pos _
    have hZ_cont : ContinuousOn Z (Set.Icc 0 t) :=
      fun s hs => (hasDerivWithinAt_Z δ hδ_cont s hs.1).continuousWithinAt.mono (fun v hv => hv.1)
    have hR_cont : ContinuousOn R (Set.Icc 0 t) := hZ_cont.mul (hm_cont.mono (fun s hs => hs.1))
    have hZR_deriv : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt (fun u => Z u - R u) (-(a s * R s)) s := by
      intro s hs
      have hZ_d : HasDerivAt Z (-(δ s) * Z s) s :=
        (hasDerivWithinAt_Z δ hδ_cont s (le_of_lt hs.1)).hasDerivAt (Ici_mem_nhds hs.1)
      have hR_d : HasDerivAt R (a s * R s - κ s * Z s) s :=
        (hR_main s (le_of_lt hs.1)).2.hasDerivAt (Ici_mem_nhds hs.1)
      have hsub := hZ_d.sub hR_d
      convert hsub using 1
      rw [hδκ s (le_of_lt hs.1)]
      ring
    have hint_aR : IntervalIntegrable (fun s => -(a s * R s)) volume 0 t :=
      (((ha_cont.mono (fun s hs => hs.1)).mul hR_cont).neg).intervalIntegrable_of_Icc (le_of_lt ht)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt ht)
      (hZ_cont.sub hR_cont) hZR_deriv hint_aR
    rw [intervalIntegral.integral_neg] at hftc
    simp only [Pi.sub_apply] at hftc
    have hZ0 : Z 0 = 1 := by simp [Z]
    have hZ_eq : Z t = 1 + R t - R 0 - ∫ s in (0 : ℝ)..t, a s * R s := by linarith
    have hR_d : HasDerivAt R (a t * R t - κ t * Z t) t :=
      (hR_main t (le_of_lt ht)).2.hasDerivAt (Ici_mem_nhds ht)
    refine ⟨hZ_eq, hZ_pos, ?_⟩
    rw [hR_d.deriv]
    field_simp [ne_of_gt hZ_pos]
    ring

/-- Target 03 (§3.1, Lemma 3.1 & Theorem 1.2 part 1): Boundary slope identity
`∂_x w₁(t, 0) = a(t) w₂(t, 0)`, exact scalar gauge cancellation of `2 δ(t)` via `U = Z² w`,
six-field `(U, J)` causal uniqueness of `a(t)` completely independent of `(κ, δ)`, and joint
recovery of the time-varying mutation clock `κ(t)` in both linear (`δ ≡ 0`) and symmetric
two-state (`δ ≡ κ`) models. -/
theorem t03_gauge_elimination_and_joint_recovery :
    (∀ (a δ : ℝ → ℝ) (w₁ w₂ : ℝ → ℝ → ℝ),
      ContinuousOn a (Set.Ici 0) → ContinuousOn δ (Set.Ici 0) →
      ContinuousOn (fun p : ℝ × ℝ => w₂ p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) →
      (∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
        w₁ t x = ∫ u in (0 : ℝ)..x, expFactor a δ 5 t u * a (t + u) * w₂ (t + u) (x - u)) →
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (w₁ t) (a t * w₂ t 0) (Set.Ici 0) 0) ∧
    (∀ (a δ : ℝ → ℝ) (w : Fin 3 → ℝ → ℝ → ℝ),
      ContinuousOn a (Set.Ici 0) → ContinuousOn δ (Set.Ici 0) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      SatisfiesInwardTransport a δ w →
      let Z : ℝ → ℝ := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, δ s))
      let U : Fin 3 → ℝ → ℝ → ℝ := fun i t x => (Z t) ^ 2 * w i t x
      Z 0 = 1 ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt Z (-(δ t) * Z t) (Set.Ici 0) t) ∧
      SatisfiesGaugeTransport a U) ∧
    (∀ (a₁ a₂ : ℝ → ℝ) (U₁ U₂ J₁ J₂ : Fin 3 → ℝ → ℝ → ℝ)
      (amin amax umin B T : ℝ),
      0 < umin → 0 ≤ B → 0 ≤ T →
      ContinuousOn a₁ (Set.Ici 0) → ContinuousOn a₂ (Set.Ici 0) →
      IsBoundedPos a₁ amin amax → IsBoundedPos a₂ amin amax →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => U₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => U₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => J₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => J₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
        |U₁ i t x| ≤ B ∧ |U₂ i t x| ≤ B ∧ |J₁ i t x| ≤ B ∧ |J₂ i t x| ≤ B) →
      SatisfiesGaugeTransport a₁ U₁ → SatisfiesGaugeTransport a₂ U₂ →
      SatisfiesGaugeTransport a₁ J₁ → SatisfiesGaugeTransport a₂ J₂ →
      (∀ t ∈ Set.Icc 0 T,
        umin ≤ U₁ 2 t 0 ∧ umin ≤ U₂ 2 t 0 ∧
        J₁ 1 t 0 = a₁ t * U₁ 2 t 0 ∧ J₂ 1 t 0 = a₂ t * U₂ 2 t 0) →
      (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 (2 * T), U₁ i 0 x = U₂ i 0 x ∧ J₁ i 0 x = J₂ i 0 x) →
      ∀ t ∈ Set.Icc 0 T, a₁ t = a₂ t) ∧
    (∀ (a κ δ m : ℝ → ℝ),
      ContinuousOn a (Set.Ici 0) → ContinuousOn κ (Set.Ici 0) →
      ContinuousOn δ (Set.Ici 0) → ContinuousOn m (Set.Ici 0) →
      (∀ t : ℝ, 0 ≤ t → 0 < a t ∧ 0 < m t) →
      SatisfiesMeanODE a κ δ m →
      let Z : ℝ → ℝ := fun t => Real.exp (-(∫ s in (0 : ℝ)..t, δ s))
      let R : ℝ → ℝ := fun t => Z t * m t
      let U2 : ℝ → ℝ := fun t => (Z t) ^ 2 * (a t * (m t) ^ 2 / 2)
      (∀ t : ℝ, 0 ≤ t →
        R t = Real.sqrt (2 * U2 t / a t) ∧
        HasDerivWithinAt R (a t * R t - κ t * Z t) (Set.Ici 0) t) ∧
      ((∀ t : ℝ, 0 ≤ t → δ t = 0) →
        ∀ t : ℝ, 0 < t → κ t = a t * R t - deriv R t) ∧
      ((∀ t : ℝ, 0 ≤ t → δ t = κ t) →
        ∀ t : ℝ, 0 < t →
          Z t = 1 + R t - R 0 - ∫ s in (0 : ℝ)..t, a s * R s ∧
          0 < Z t ∧
          κ t = (a t * R t - deriv R t) / Z t)) :=
  ⟨boundary_slope_identity, gauge_cancellation, six_field_uniqueness, joint_kappa_recovery⟩

end TwoLocusContrasts
