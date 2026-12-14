-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### Part 1: Continuous Integral Grönwall Inequality -/

private lemma hasDerivAt_neg_mul (C t : ℝ) :
    HasDerivAt (fun s : ℝ => -(C * s)) (-C) t := by
  have heq : (fun s : ℝ => -(C * s)) = (fun s : ℝ => (-C) * s) := by ext s; ring
  rw [heq]
  simpa using (hasDerivAt_id t).const_mul (-C)

private lemma tendsto_exp_neg_mul_atTop (α : ℝ) (hα : 0 < α) :
    Tendsto (fun x : ℝ => Real.exp (-(α * x))) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))

private lemma integrableOn_exp_neg_mul (α : ℝ) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ => Real.exp (-(α * x))) (Set.Ioi 0) volume := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-α * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi

private lemma integrableOn_pow_mul_exp_neg (n : ℕ) (α : ℝ) (hα : 0 < α) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(α * x))) (Set.Ioi 0) volume := by
  have hαne : α ≠ 0 := ne_of_gt hα
  have hdom := (integrableOn_exp_neg_mul (α / 2) (by linarith)).const_mul
    ((2 / α) ^ n * (n.factorial : ℝ))
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0 _), abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-(α * x)) = Real.exp (-(α / 2 * x)) * Real.exp (-(α / 2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  have hterm : (α / 2 * x) ^ n / (n.factorial : ℝ) ≤ Real.exp (α / 2 * x) :=
    Real.pow_div_factorial_le_exp (α / 2 * x) (by positivity) n
  have hxpow : x ^ n * Real.exp (-(α / 2 * x)) ≤ (2 / α) ^ n * (n.factorial : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left hterm
      (show 0 ≤ (2 / α) ^ n * (n.factorial : ℝ) by positivity)
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hsimp : (2 / α) ^ n * (n.factorial : ℝ) * ((α / 2 * x) ^ n / (n.factorial : ℝ)) = x ^ n := by
      have h1 : (2 / α) * (α / 2) = 1 := by field_simp [hαne]
      have h2 : (2 / α) ^ n * (n.factorial : ℝ) * ((α / 2 * x) ^ n / (n.factorial : ℝ)) =
          ((2 / α) * (α / 2)) ^ n * x ^ n := by
        rw [mul_pow, mul_pow]; field_simp [hfac]
      rw [h2, h1, one_pow, one_mul]
    linarith
  rw [hexp_split, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hxpow (le_of_lt (Real.exp_pos _))

private lemma gronwall_integral (Φ : ℝ → ℝ) (T C δ₀ : ℝ)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (_hδ₀ : 0 ≤ δ₀)
    (hcont : ContinuousOn Φ (Set.Icc 0 T))
    (_hnn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ t)
    (hle : ∀ t ∈ Set.Icc 0 T, Φ t ≤ δ₀ + C * ∫ s in (0 : ℝ)..t, Φ s) :
    ∀ t ∈ Set.Icc 0 T, Φ t ≤ δ₀ * Real.exp (C * t) := by
  let I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, Φ s
  let G : ℝ → ℝ := fun t => Real.exp (-(C * t)) * (δ₀ + C * I t)
  have hint_all : ∀ t ∈ Set.Icc 0 T, IntervalIntegrable Φ volume 0 t := by
    intro t ht
    exact (hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hI_cont : ContinuousOn I (Set.Icc 0 T) := by
    have hIntT : IntegrableOn Φ (Set.uIcc 0 T) volume := by
      rw [Set.uIcc_of_le hT]; exact hcont.integrableOn_Icc
    have h := intervalIntegral.continuousOn_primitive_interval hIntT
    rwa [Set.uIcc_of_le hT] at h
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.add (continuousOn_const.mul hI_cont))
  have hG_deriv : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt G (Real.exp (-(C * t)) * (C * (Φ t - (δ₀ + C * I t)))) t := by
    intro t ht
    have hI_d : HasDerivAt I (Φ t) t := by
      have hInt : IntervalIntegrable Φ volume 0 t := hint_all t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hcont_at : ContinuousAt Φ t := hcont.continuousAt (Icc_mem_nhds ht.1 ht.2)
      exact intervalIntegral.integral_hasDerivAt_right hInt
        ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hcont_at
    have hexp_d : HasDerivAt (fun s => Real.exp (-(C * s))) (Real.exp (-(C * t)) * (-C)) t :=
      (hasDerivAt_neg_mul C t).exp
    have hlin_d : HasDerivAt (fun s => δ₀ + C * I s) (C * Φ t) t :=
      (hI_d.const_mul C).const_add δ₀
    have hmul := hexp_d.mul hlin_d
    convert hmul using 1
    ring
  have hG_anti : AntitoneOn G (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hG_cont
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hG_deriv t ht).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hG_deriv t ht).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) ?_
    refine mul_nonpos_of_nonneg_of_nonpos hC ?_
    linarith [hle t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  intro t ht
  have hG_le : G t ≤ G 0 := hG_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  have hG0 : G 0 = δ₀ := by simp [G, I]
  rw [hG0] at hG_le
  have hmul : δ₀ + C * I t ≤ δ₀ * Real.exp (C * t) := by
    have h1 := mul_le_mul_of_nonneg_left hG_le (le_of_lt (Real.exp_pos (C * t)))
    have h2 : Real.exp (C * t) * G t = δ₀ + C * I t := by
      simp only [G]
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf; simp
    linarith
  exact (hle t ht).trans hmul

/-! ### Part 2: Laplace Uniqueness on Arithmetic Grids `{k r₀}` -/

private lemma laplace_zero_arith {d : ℝ → ℝ} {M c r₀ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀)
    (hd_cont : ContinuousOn d (Set.Ici 0))
    (hd_bdd : ∀ x : ℝ, 0 ≤ x → |d x| ≤ M * Real.exp (-(c * x)))
    (hzero : ∀ k : ℕ, laplaceReal d (((k : ℝ) + 1) * r₀) = 0) :
    ∀ x : ℝ, 0 ≤ x → d x = 0 := by
  have hr₀_ne : r₀ ≠ 0 := ne_of_gt hr₀
  let f : ℝ → ℝ := fun y => if 0 < y then d (-(1 / r₀) * Real.log y) else 0
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    intro y hy
    by_cases hy0 : 0 < y
    · have hlog_nonneg : 0 ≤ -(1 / r₀) * Real.log y := by
        have hlog_le : Real.log y ≤ 0 := Real.log_nonpos (le_of_lt hy0) hy.2
        have : 0 ≤ 1 / r₀ := by positivity
        nlinarith
      have hcont_at : ContinuousWithinAt (fun z => d (-(1 / r₀) * Real.log z)) (Set.Icc 0 1) y := by
        have hcomp : ContinuousWithinAt (fun z => -(1 / r₀) * Real.log z) (Set.Icc 0 1) y :=
          continuousWithinAt_const.mul
            (Real.continuousAt_log (ne_of_gt hy0)).continuousWithinAt
        refine ContinuousWithinAt.comp (g := d) (f := fun z => -(1 / r₀) * Real.log z)
          (hd_cont (-(1 / r₀) * Real.log y) hlog_nonneg) hcomp ?_
        intro z hz
        by_cases hz0 : 0 < z
        · have hlog_le : Real.log z ≤ 0 := Real.log_nonpos (le_of_lt hz0) hz.2
          have : 0 ≤ 1 / r₀ := by positivity
          change 0 ≤ -(1 / r₀) * Real.log z
          nlinarith
        · have hz_eq : z = 0 := le_antisymm (not_lt.mp hz0) hz.1
          subst hz_eq; simp
      have hev : f =ᶠ[nhdsWithin y (Set.Icc 0 1)] (fun z => d (-(1 / r₀) * Real.log z)) := by
        have hopen : Set.Ioi (0 : ℝ) ∈ nhds y := isOpen_Ioi.mem_nhds hy0
        filter_upwards [nhdsWithin_le_nhds hopen] with z hz
        have hz_pos : 0 < z := Set.mem_Ioi.mp hz
        simp [f, hz_pos]
      exact hcont_at.congr_of_eventuallyEq hev (by simp [f, hy0])
    · have hyeq : y = 0 := le_antisymm (not_lt.mp hy0) hy.1
      subst hyeq
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      have hexp_pos : 0 < c / r₀ := div_pos hc hr₀
      have htend : Tendsto (fun z : ℝ => (|M| + 1) * z ^ (c / r₀))
          (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
        have h0 : Tendsto (fun z : ℝ => z ^ (c / r₀)) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
          have hc0 := (Real.continuousAt_rpow_const (0 : ℝ) (c / r₀)
            (Or.inr (le_of_lt hexp_pos))).continuousWithinAt (s := Set.Ici 0)
          have ht0 := hc0.tendsto
          rwa [Real.zero_rpow (ne_of_gt hexp_pos)] at ht0
        simpa using h0.const_mul (|M| + 1)
      rw [Metric.tendsto_nhdsWithin_nhds] at htend
      obtain ⟨δ, hδ_pos, hδ_bnd⟩ := htend ε hε
      refine ⟨min δ 1, lt_min hδ_pos one_pos, fun z hz hdist => ?_⟩
      simp only [f, lt_irrefl, ↓reduceIte, Real.dist_eq, sub_zero]
      by_cases hz0 : 0 < z
      · simp only [hz0, ↓reduceIte]
        have harg_nn : 0 ≤ -(1 / r₀) * Real.log z := by
          have hlog_le : Real.log z ≤ 0 := Real.log_nonpos (le_of_lt hz0) hz.2
          have : 0 ≤ 1 / r₀ := by positivity
          nlinarith
        have h1 := hd_bdd (-(1 / r₀) * Real.log z) harg_nn
        have hpow : Real.exp (-(c * (-(1 / r₀) * Real.log z))) = z ^ (c / r₀) := by
          rw [Real.rpow_def_of_pos hz0]
          congr 1; field_simp [hr₀_ne]
        rw [hpow] at h1
        have h2 : M * z ^ (c / r₀) ≤ (|M| + 1) * z ^ (c / r₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (le_of_lt hz0) _)
          linarith [le_abs_self M]
        have h3 := hδ_bnd hz.1 (lt_of_lt_of_le hdist (min_le_left _ _))
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt hz0) _))] at h3
        linarith
      · simp [hz0, hε]
  have hmom : ∀ k : ℕ, ∫ y in (0 : ℝ)..1, y ^ k * f y = 0 := by
    intro k
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    let φ : ℝ → ℝ := fun x => Real.exp (-(r₀ * x))
    have hφ_inj : Set.InjOn φ (Set.Ioi 0) := by
      intro x₁ _ x₂ _ h
      have h' := Real.exp_injective h
      nlinarith
    have hφ_img : φ '' Set.Ioi (0 : ℝ) = Set.Ioo 0 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hx])⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨-(Real.log y) / r₀, ?_, ?_⟩
        · have : Real.log y < 0 := Real.log_neg hy0 hy1
          exact div_pos (by linarith) hr₀
        · dsimp [φ]
          have : -(r₀ * (-(Real.log y) / r₀)) = Real.log y := by field_simp [hr₀_ne]
          rw [this, Real.exp_log hy0]
    have hφ_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivWithinAt φ (-r₀ * Real.exp (-(r₀ * x))) (Set.Ioi 0) x := by
      intro x _
      have he := (hasDerivAt_neg_mul r₀ x).exp
      convert he.hasDerivWithinAt using 1
      ring
    rw [← hφ_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ_deriv hφ_inj]
    have heq : ∀ x ∈ Set.Ioi (0 : ℝ),
        |-r₀ * Real.exp (-(r₀ * x))| • ((φ x) ^ k * f (φ x)) =
          r₀ * (Real.exp (-(((k : ℝ) + 1) * r₀ * x)) * d x) := by
      intro x _
      rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos hr₀, abs_of_pos (Real.exp_pos _)]
      have hφ_pos : 0 < φ x := Real.exp_pos _
      have harg : -(1 / r₀) * Real.log (φ x) = x := by
        dsimp [φ]; rw [Real.log_exp]; field_simp [hr₀_ne]
      simp only [f, hφ_pos, ↓reduceIte, harg]
      have hpow : Real.exp (-(r₀ * x)) * (Real.exp (-(r₀ * x))) ^ k =
          Real.exp (-(((k : ℝ) + 1) * r₀ * x)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      calc r₀ * Real.exp (-(r₀ * x)) * ((Real.exp (-(r₀ * x))) ^ k * d x)
          = r₀ * ((Real.exp (-(r₀ * x)) * (Real.exp (-(r₀ * x))) ^ k) * d x) := by ring
        _ = r₀ * (Real.exp (-(((k : ℝ) + 1) * r₀ * x)) * d x) := by rw [hpow]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
    change r₀ * laplaceReal d (((k : ℝ) + 1) * r₀) = 0
    rw [hzero k, mul_zero]
  have hpoly : ∀ P : Polynomial ℝ, ∫ y in (0 : ℝ)..1, P.eval y * f y = 0 := by
    intro P
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      have hint_p : IntervalIntegrable (fun y => p.eval y * f y) volume 0 1 :=
        (p.continuous.continuousOn.mul hf_cont).intervalIntegrable_of_Icc zero_le_one
      have hint_q : IntervalIntegrable (fun y => q.eval y * f y) volume 0 1 :=
        (q.continuous.continuousOn.mul hf_cont).intervalIntegrable_of_Icc zero_le_one
      have heq : (fun y => (p + q).eval y * f y) = (fun y => p.eval y * f y + q.eval y * f y) := by
        ext y; simp [Polynomial.eval_add, add_mul]
      rw [heq, intervalIntegral.integral_add hint_p hint_q, hp, hq, add_zero]
    | monomial n a =>
      have heq : (fun y => (Polynomial.monomial n a).eval y * f y) = (fun y => a * (y ^ n * f y)) := by
        ext y; simp [Polynomial.eval_monomial]; ring
      rw [heq, intervalIntegral.integral_const_mul, hmom n, mul_zero]
  have hint_f2 : IntervalIntegrable (fun y => (f y) ^ 2) volume 0 1 :=
    (hf_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  obtain ⟨y0, _, hy0_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont.abs
  set Bf : ℝ := |f y0|
  have hBf_nn : 0 ≤ Bf := abs_nonneg _
  have hBf : ∀ y ∈ Set.Icc (0 : ℝ) 1, |f y| ≤ Bf := fun y hy => hy0_max hy
  have hf2_zero : ∫ y in (0 : ℝ)..1, (f y) ^ 2 = 0 := by
    have hnn_int : 0 ≤ ∫ y in (0 : ℝ)..1, (f y) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun y _ => sq_nonneg _)
    refine le_antisymm ?_ hnn_int
    refine le_of_forall_pos_le_add (fun ε hε => ?_)
    rw [zero_add]
    let fC : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun y => f y.1, hf_cont.domRestrict⟩
    have hδ_pos : 0 < ε / (Bf + 1) := div_pos hε (by linarith)
    obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (a := 0) (b := 1) fC (ε / (Bf + 1)) hδ_pos
    have hsub_eq : ∫ y in (0 : ℝ)..1, (f y) ^ 2 =
        ∫ y in (0 : ℝ)..1, (f y - P.eval y) * f y := by
      have hint_P : IntervalIntegrable (fun y => P.eval y * f y) volume 0 1 :=
        (P.continuous.continuousOn.mul hf_cont).intervalIntegrable_of_Icc zero_le_one
      have heq : (fun y => (f y - P.eval y) * f y) = (fun y => (f y) ^ 2 - P.eval y * f y) := by
        ext y; ring
      rw [heq, intervalIntegral.integral_sub hint_f2 hint_P, hpoly P, sub_zero]
    rw [hsub_eq]
    have hle_int : ∫ y in (0 : ℝ)..1, (f y - P.eval y) * f y ≤
        ∫ _ in (0 : ℝ)..1, (ε / (Bf + 1)) * Bf := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((hf_cont.sub P.continuous.continuousOn).mul hf_cont).intervalIntegrable_of_Icc zero_le_one)
        intervalIntegrable_const (fun y hy => ?_)
      have h1 : (f y - P.eval y) * f y ≤ |(f y - P.eval y) * f y| := le_abs_self _
      rw [abs_mul] at h1
      have hPy : |f y - P.eval y| ≤ ε / (Bf + 1) := by
        have hspec := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc 0 1) - fC) ⟨y, hy⟩
        have hlt := lt_of_le_of_lt hspec hP
        simp only [ContinuousMap.coe_sub, Pi.sub_apply, Polynomial.toContinuousMapOn_apply,
          Real.norm_eq_abs, fC] at hlt
        rw [abs_sub_comm]; exact le_of_lt hlt
      exact h1.trans (mul_le_mul hPy (hBf y hy) (abs_nonneg _) (le_of_lt hδ_pos))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
    have hfin : (1 - (0 : ℝ)) * ((ε / (Bf + 1)) * Bf) ≤ ε := by
      have hrew : (1 - (0 : ℝ)) * ((ε / (Bf + 1)) * Bf) = ε * (Bf / (Bf + 1)) := by ring
      rw [hrew]
      have : Bf / (Bf + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      nlinarith
    exact hle_int.trans hfin
  have hf_zero : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = 0 := by
    intro y hy
    have hsq0 : (f y) ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < (f y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hlt : 0 < ∫ z in (0 : ℝ)..1, (f z) ^ 2 :=
        intervalIntegral.integral_pos zero_lt_one (hf_cont.pow 2) (fun z _ => sq_nonneg _) ⟨y, hy, hpos⟩
      linarith
    exact sq_eq_zero_iff.mp hsq0
  intro x hx
  have hy_pos : 0 < Real.exp (-(r₀ * x)) := Real.exp_pos _
  have hy_le : Real.exp (-(r₀ * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hfy := hf_zero (Real.exp (-(r₀ * x))) ⟨le_of_lt hy_pos, hy_le⟩
  have harg : -(1 / r₀) * Real.log (Real.exp (-(r₀ * x))) = x := by
    rw [Real.log_exp]; field_simp [hr₀_ne]
  simp only [f, hy_pos, ↓reduceIte] at hfy
  rwa [harg] at hfy

/-! ### Part 3: Laplace Uniqueness on Open Intervals via Real-Analytic Continuation -/

private lemma integral_pow_mul_exp_Ioi (n : ℕ) (α : ℝ) (hα : 0 < α) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(α * x)) = (n.factorial : ℝ) / α ^ (n + 1) := by
  have hαne : α ≠ 0 := ne_of_gt hα
  induction n with
  | zero =>
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun u => -(Real.exp (-(α * u)) / α)) (Real.exp (-(α * x))) x := by
      intro x _
      have h2 := ((hasDerivAt_neg_mul α x).exp.div_const α).neg
      convert h2 using 1; field_simp [hαne]
    have htend : Tendsto (fun x => -(Real.exp (-(α * x)) / α)) atTop (nhds 0) := by
      simpa using ((tendsto_exp_neg_mul_atTop α hα).div_const α).neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul α hα) htend
    simpa [pow_zero, one_mul, Nat.factorial_zero, pow_one] using h
  | succ k ih =>
    let F : ℝ → ℝ := fun x => -(x ^ (k + 1) * Real.exp (-(α * x)) / α)
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (x ^ (k + 1) * Real.exp (-(α * x)) -
          ((k + 1 : ℝ) / α) * (x ^ k * Real.exp (-(α * x)))) x := by
      intro x _
      have h1 : HasDerivAt (fun u => u ^ (k + 1)) ((k + 1 : ℝ) * x ^ k) x := by
        simpa using (hasDerivAt_pow (k + 1) x)
      have h2 := (hasDerivAt_neg_mul α x).exp
      have hmul := ((h1.mul h2).div_const α).neg
      convert hmul using 1
      field_simp [hαne]; ring
    have htend : Tendsto F atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)
      have hcomp := h0.comp (tendsto_id.const_mul_atTop hα)
      have hdiv : Tendsto (fun x : ℝ => -(((α * x) ^ (k + 1) * Real.exp (-(α * x))) / α ^ (k + 2)))
          atTop (nhds 0) := by
        simpa using (hcomp.div_const (α ^ (k + 2))).neg
      refine hdiv.congr (fun x => ?_)
      dsimp [F]
      rw [mul_pow]; field_simp [hαne]; ring
    have hint_k := integrableOn_pow_mul_exp_neg k α hα
    have hint_k1 := integrableOn_pow_mul_exp_neg (k + 1) α hα
    have hint_diff : IntegrableOn (fun x => x ^ (k + 1) * Real.exp (-(α * x)) -
        ((k + 1 : ℝ) / α) * (x ^ k * Real.exp (-(α * x)))) (Set.Ioi 0) volume :=
      hint_k1.sub (hint_k.const_mul _)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_diff htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hint_k1 (hint_k.const_mul _), integral_const_mul, ih] at hftc
    have hval : ∫ x in Set.Ioi (0 : ℝ), x ^ (k + 1) * Real.exp (-(α * x)) =
        ((k + 1 : ℝ) / α) * ((k.factorial : ℝ) / α ^ (k + 1)) := by linarith
    rw [hval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hαne]; ring

private lemma laplace_analyticOnNhd {d : ℝ → ℝ} {M c : ℝ} (hc : 0 < c)
    (hd_cont : ContinuousOn d (Set.Ici 0))
    (hd_bdd : ∀ x : ℝ, 0 ≤ x → |d x| ≤ M * Real.exp (-(c * x))) :
    AnalyticOnNhd ℝ (laplaceReal d) (Set.Ioi (-(c / 2))) := by
  intro r₀ hr₀
  have hα_pos : 0 < r₀ + c := by linarith [Set.mem_Ioi.mp hr₀]
  set ρ : ℝ := (r₀ + c) / 2
  have hρ_pos : 0 < ρ := by positivity
  let coeff : ℕ → ℝ := fun n =>
    ((-1 : ℝ) ^ n / (n.factorial : ℝ)) *
      ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r₀ * x)) * d x
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (coeff n)
  have hint_term : ∀ n : ℕ,
      IntegrableOn (fun x => x ^ n * Real.exp (-(r₀ * x)) * d x) (Set.Ioi 0) volume := by
    intro n
    have hdom := (integrableOn_pow_mul_exp_neg n (r₀ + c) hα_pos).const_mul |M|
    have hmeas : AEStronglyMeasurable (fun x => x ^ n * Real.exp (-(r₀ * x)) * d x)
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (Continuous.continuousOn (by fun_prop)).mul (hd_cont.mono (fun x hx => le_of_lt hx))
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _),
      abs_of_pos (Real.exp_pos _)]
    have hexp_eq : Real.exp (-(r₀ * x)) * Real.exp (-(c * x)) = Real.exp (-((r₀ + c) * x)) := by
      rw [← Real.exp_add]; ring_nf
    calc x ^ n * Real.exp (-(r₀ * x)) * |d x|
        ≤ x ^ n * Real.exp (-(r₀ * x)) * (|M| * Real.exp (-(c * x))) :=
          mul_le_mul_of_nonneg_left ((hd_bdd x hx0).trans
            (mul_le_mul_of_nonneg_right (le_abs_self M) (le_of_lt (Real.exp_pos _))))
            (mul_nonneg (pow_nonneg hx0 _) (le_of_lt (Real.exp_pos _)))
      _ = |M| * (x ^ n * Real.exp (-((r₀ + c) * x))) := by rw [← hexp_eq]; ring
  have hball : HasFPowerSeriesOnBall (laplaceReal d) p r₀ (ENNReal.ofReal ρ) := by
    refine ⟨?_, by positivity, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound p (|M| / (r₀ + c) + 1) ?_
      intro n
      have hnorm_p : ‖p n‖ ≤ |coeff n| := by
        simp [p, ContinuousMultilinearMap.norm_mkPiRing]
      have hcoeff_le : |coeff n| ≤ |M| / (r₀ + c) ^ (n + 1) := by
        dsimp [coeff]
        rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        have hint_bnd : |∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r₀ * x)) * d x| ≤
            |M| * ((n.factorial : ℝ) / (r₀ + c) ^ (n + 1)) := by
          rw [← integral_pow_mul_exp_Ioi n (r₀ + c) hα_pos, ← integral_const_mul, ← Real.norm_eq_abs]
          refine (norm_integral_le_integral_norm _).trans ?_
          have hdom := (integrableOn_pow_mul_exp_neg n (r₀ + c) hα_pos).const_mul |M|
          refine setIntegral_mono_on (hint_term n).norm hdom measurableSet_Ioi (fun x hx => ?_)
          have hx0 : 0 ≤ x := le_of_lt hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _),
            abs_of_pos (Real.exp_pos _)]
          have hexp_eq : Real.exp (-(r₀ * x)) * Real.exp (-(c * x)) = Real.exp (-((r₀ + c) * x)) := by
            rw [← Real.exp_add]; ring_nf
          calc x ^ n * Real.exp (-(r₀ * x)) * |d x|
              ≤ x ^ n * Real.exp (-(r₀ * x)) * (|M| * Real.exp (-(c * x))) :=
                mul_le_mul_of_nonneg_left ((hd_bdd x hx0).trans
                  (mul_le_mul_of_nonneg_right (le_abs_self M) (le_of_lt (Real.exp_pos _))))
                  (mul_nonneg (pow_nonneg hx0 _) (le_of_lt (Real.exp_pos _)))
            _ = |M| * (x ^ n * Real.exp (-((r₀ + c) * x))) := by rw [← hexp_eq]; ring
        have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
        calc 1 / (n.factorial : ℝ) * |∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-(r₀ * x)) * d x|
            ≤ 1 / (n.factorial : ℝ) * (|M| * ((n.factorial : ℝ) / (r₀ + c) ^ (n + 1))) :=
              mul_le_mul_of_nonneg_left hint_bnd (by positivity)
          _ = |M| / (r₀ + c) ^ (n + 1) := by field_simp [ne_of_gt hfac_pos]
      rw [Real.coe_toNNReal ρ (le_of_lt hρ_pos)]
      calc ‖p n‖ * ρ ^ n
          ≤ |M| / (r₀ + c) ^ (n + 1) * ρ ^ n :=
            mul_le_mul_of_nonneg_right (hnorm_p.trans hcoeff_le) (pow_nonneg (le_of_lt hρ_pos) _)
        _ = (|M| / (r₀ + c)) * (1 / 2) ^ n := by
            have hρ_mul : ρ = (1 / 2 : ℝ) * (r₀ + c) := by dsimp [ρ]; ring
            rw [hρ_mul, mul_pow, pow_succ]
            field_simp [ne_of_gt hα_pos]
        _ ≤ (|M| / (r₀ + c)) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
        _ ≤ |M| / (r₀ + c) + 1 := by linarith
    · intro h hh
      have hh_lt : |h| < ρ := by
        simpa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_lt_ofReal_iff hρ_pos] using hh
      let f_n : ℕ → ℝ → ℝ := fun n x =>
        ((-h) ^ n / (n.factorial : ℝ)) * (x ^ n * Real.exp (-(r₀ * x)) * d x)
      have hmeas_fn : ∀ n, AEStronglyMeasurable (f_n n) (volume.restrict (Set.Ioi 0)) := by
        intro n
        exact (hint_term n).const_mul _ |>.aestronglyMeasurable
      have hbound_n : ∀ n : ℕ,
          ∫⁻ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ₑ ≤
            ENNReal.ofReal ((|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n) := by
        intro n
        have hint_g : IntegrableOn (fun x => (|h| ^ n / (n.factorial : ℝ)) *
            (|M| * (x ^ n * Real.exp (-((r₀ + c) * x))))) (Set.Ioi 0) volume :=
          ((integrableOn_pow_mul_exp_neg n (r₀ + c) hα_pos).const_mul |M|).const_mul _
        have hlint_le : ∫⁻ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ₑ ≤
            ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal ((|h| ^ n / (n.factorial : ℝ)) *
              (|M| * (x ^ n * Real.exp (-((r₀ + c) * x))))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [f_n]
          have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hfac_pos,
            abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _), abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hexp_eq : Real.exp (-(r₀ * x)) * Real.exp (-(c * x)) = Real.exp (-((r₀ + c) * x)) := by
            rw [← Real.exp_add]; ring_nf
          calc x ^ n * Real.exp (-(r₀ * x)) * |d x|
              ≤ x ^ n * Real.exp (-(r₀ * x)) * (|M| * Real.exp (-(c * x))) :=
                mul_le_mul_of_nonneg_left ((hd_bdd x hx0).trans
                  (mul_le_mul_of_nonneg_right (le_abs_self M) (le_of_lt (Real.exp_pos _))))
                  (mul_nonneg (pow_nonneg hx0 _) (le_of_lt (Real.exp_pos _)))
            _ = |M| * (x ^ n * Real.exp (-((r₀ + c) * x))) := by rw [← hexp_eq]; ring
        have hnn_g : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))),
            0 ≤ (|h| ^ n / (n.factorial : ℝ)) * (|M| * (x ^ n * Real.exp (-((r₀ + c) * x)))) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
          positivity
        rw [← ofReal_integral_eq_lintegral_ofReal hint_g hnn_g] at hlint_le
        refine hlint_le.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [integral_const_mul, integral_const_mul, integral_pow_mul_exp_Ioi n (r₀ + c) hα_pos]
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have heq : |h| ^ n / (n.factorial : ℝ) * (|M| * ((n.factorial : ℝ) / (r₀ + c) ^ (n + 1))) =
            (|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n := by
          rw [div_pow, pow_succ]; field_simp [hfac, ne_of_gt hα_pos]
        exact le_of_eq heq
      have hq_lt : |h| / (r₀ + c) < 1 := by
        rw [div_lt_one hα_pos]; dsimp [ρ] at hh_lt; linarith
      have hsum_real : Summable (fun n : ℕ => (|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n) :=
        (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left _
      have hnorm_sum : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ₑ) ≠ ⊤ := by
        have hle_tsum : (∑' n : ℕ, ∫⁻ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ₑ) ≤
            ∑' n : ℕ, ENNReal.ofReal ((|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n) :=
          ENNReal.tsum_le_tsum hbound_n
        have hlt_top : (∑' n : ℕ, ENNReal.ofReal ((|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n)) < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
          exact ENNReal.ofReal_lt_top
        exact ne_of_lt (lt_of_le_of_lt hle_tsum hlt_top)
      have htsum_eq := integral_tsum hmeas_fn hnorm_sum
      -- Identify ∑' n, f_n n x = Real.exp (-((r₀ + h) * x)) * d x
      have hpt : ∀ x : ℝ, (∑' n : ℕ, f_n n x) = Real.exp (-((r₀ + h) * x)) * d x := by
        intro x
        have hexp_ser : HasSum (fun n : ℕ => (-h * x) ^ n / (n.factorial : ℝ)) (Real.exp (-h * x)) := by
          rw [Real.exp_eq_exp_ℝ]
          simpa [div_eq_inv_mul] using (NormedSpace.expSeries_div_hasSum_exp (-h * x))
        have hmul_ser := hexp_ser.mul_right (Real.exp (-(r₀ * x)) * d x)
        have hcongr : (fun n : ℕ => (-h * x) ^ n / (n.factorial : ℝ) * (Real.exp (-(r₀ * x)) * d x)) =
            (fun n : ℕ => f_n n x) := by
          ext n; dsimp [f_n]; rw [mul_pow]; ring
        rw [hcongr] at hmul_ser
        rw [hmul_ser.tsum_eq]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      have hterm_eq : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f_n n x = p n (fun _ => h) := by
        intro n
        dsimp [f_n, p, coeff]
        rw [integral_const_mul]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hpow : (-h) ^ n = (-1 : ℝ) ^ n * h ^ n := by rw [← mul_pow]; simp
        rw [hpow]; ring
      have hsummable : Summable (fun n : ℕ => p n (fun _ => h)) := by
        refine Summable.of_norm_bounded (g := fun n => (|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n)
          hsum_real (fun n => ?_)
        rw [← hterm_eq n]
        have h1 : ‖∫ x in Set.Ioi (0 : ℝ), f_n n x‖ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ :=
          norm_integral_le_integral_norm _
        have h2 : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖f_n n x‖) =
            ∫⁻ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ₑ := by
          rw [ofReal_integral_eq_lintegral_ofReal ((hint_term n).const_mul _).norm
            (Eventually.of_forall (fun _ => norm_nonneg _))]
          exact lintegral_congr (fun x => ofReal_norm (f_n n x))
        have h3 : ENNReal.ofReal (∫ x in Set.Ioi (0 : ℝ), ‖f_n n x‖) ≤
            ENNReal.ofReal ((|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n) := by
          rw [h2]; exact hbound_n n
        have h4 : ∫ x in Set.Ioi (0 : ℝ), ‖f_n n x‖ ≤ (|M| / (r₀ + c)) * (|h| / (r₀ + c)) ^ n :=
          (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h3
        exact h1.trans h4
      have htsum_final : (∑' n : ℕ, p n (fun _ => h)) = laplaceReal d (r₀ + h) := by
        have h1 : (∑' n : ℕ, p n (fun _ => h)) = ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), f_n n x := by
          congr 1; ext n; exact (hterm_eq n).symm
        rw [h1, ← htsum_eq]
        unfold laplaceReal
        congr 1; ext x; exact hpt x
      rw [← htsum_final]
      exact hsummable.hasSum
  exact ⟨p, ENNReal.ofReal ρ, hball⟩

private lemma laplace_zero_Ioo {d : ℝ → ℝ} {M c r₁ r₂ : ℝ}
    (hc : 0 < c) (hr₁ : 0 < r₁) (h12 : r₁ < r₂)
    (hd_cont : ContinuousOn d (Set.Ici 0))
    (hd_bdd : ∀ x : ℝ, 0 ≤ x → |d x| ≤ M * Real.exp (-(c * x)))
    (hzero : ∀ r ∈ Set.Ioo r₁ r₂, laplaceReal d r = 0) :
    ∀ x : ℝ, 0 ≤ x → d x = 0 := by
  have hana := laplace_analyticOnNhd hc hd_cont hd_bdd
  have hmid_mem : (r₁ + r₂) / 2 ∈ Set.Ioi (-(c / 2)) := by
    change -(c / 2) < (r₁ + r₂) / 2; linarith
  have hev : laplaceReal d =ᶠ[nhds ((r₁ + r₂) / 2)] 0 := by
    have hopen : Set.Ioo r₁ r₂ ∈ nhds ((r₁ + r₂) / 2) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [hopen] with r hr
    exact hzero r hr
  have hall : Set.EqOn (laplaceReal d) 0 (Set.Ioi (-(c / 2))) :=
    hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi hmid_mem hev
  refine laplace_zero_arith hc one_pos hd_cont hd_bdd (fun k => ?_)
  have hk_mem : ((k : ℝ) + 1) * 1 ∈ Set.Ioi (-(c / 2)) := by
    change -(c / 2) < ((k : ℝ) + 1) * 1
    have : 0 < ((k : ℝ) + 1) * 1 := by positivity
    linarith
  exact hall hk_mem

/-! ### Part 4: Quantitative Causal Stability and Global Two-Diploid Identifiability -/

private lemma continuousOn_sSup_unit {f : ℝ → ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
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

private lemma two_diploid_causal_stability
    (a₁ a₂ m₁ m₂ : ℝ → ℝ) (w₁ w₂ : Fin 3 → ℝ → ℝ → ℝ)
    (κ δ amin amax mmin Bw T : ℝ)
    (_hκ : 0 < κ) (hδ : 0 ≤ δ) (hmmin : 0 < mmin) (hBw : 0 ≤ Bw) (hT : 0 ≤ T)
    (ha₁_cont : ContinuousOn a₁ (Set.Ici 0)) (ha₂_cont : ContinuousOn a₂ (Set.Ici 0))
    (hm₁_cont : ContinuousOn m₁ (Set.Ici 0)) (hm₂_cont : ContinuousOn m₂ (Set.Ici 0))
    (ha₁ : IsBoundedPos a₁ amin amax) (ha₂ : IsBoundedPos a₂ amin amax)
    (hm_lb : ∀ t : ℝ, 0 ≤ t → mmin ≤ m₁ t ∧ mmin ≤ m₂ t)
    (hm₁_ode : SatisfiesMeanODE a₁ (fun _ => κ) (fun _ => δ) m₁)
    (hm₂_ode : SatisfiesMeanODE a₂ (fun _ => κ) (fun _ => δ) m₂)
    (hw₁_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hw₂_cont : ∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hw_bdd : ∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x → |w₁ i t x| ≤ Bw ∧ |w₂ i t x| ≤ Bw)
    (hw₁_tr : SatisfiesInwardTransport a₁ (fun _ => δ) w₁)
    (hw₂_tr : SatisfiesInwardTransport a₂ (fun _ => δ) w₂)
    (hw₁_bd : SatisfiesBoundaryTrace a₁ m₁ w₁)
    (hw₂_bd : SatisfiesBoundaryTrace a₂ m₂ w₂) :
    ∃ C_T : ℝ, 0 < C_T ∧
      ∀ ε₀ : ℝ, 0 ≤ ε₀ →
        |m₁ 0 - m₂ 0| ≤ ε₀ →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 (2 * T), |w₁ i 0 x - w₂ i 0 x| ≤ ε₀) →
        ∀ t ∈ Set.Icc 0 T, |a₁ t - a₂ t| ≤ C_T * ε₀ := by
  obtain ⟨hamin_pos, _, ha₁_bnd⟩ := ha₁
  obtain ⟨_, _, ha₂_bnd⟩ := ha₂
  -- Uniform upper bound Bm on |m₁|, |m₂| over [0, T]
  obtain ⟨tm1, _, htm1⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    ((hm₁_cont.mono (fun t ht => ht.1)).abs)
  obtain ⟨tm2, _, htm2⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT)
    ((hm₂_cont.mono (fun t ht => ht.1)).abs)
  set Bm : ℝ := max |m₁ tm1| |m₂ tm2| + 1
  have hBm_pos : 0 < Bm := by positivity
  have hm_ub : ∀ t ∈ Set.Icc 0 T, |m₁ t| ≤ Bm ∧ |m₂ t| ≤ Bm := fun t ht =>
    ⟨(htm1 ht).trans (le_trans (le_max_left _ _) (by linarith)),
     (htm2 ht).trans (le_trans (le_max_right _ _) (by linarith))⟩
  -- Lipschitz constant La for |a₁ s - a₂ s| in terms of |w₁ 2 s 0 - w₂ 2 s 0| and |m₁ s - m₂ s|
  set La : ℝ := 2 / mmin ^ 2 + 4 * Bw * Bm / mmin ^ 4 + 1
  have hLa_pos : 0 < La := by positivity
  have ha_lip : ∀ s ∈ Set.Icc 0 T,
      |a₁ s - a₂ s| ≤ La * (|w₁ 2 s 0 - w₂ 2 s 0| + |m₁ s - m₂ s|) := by
    intro s hs
    have hbd1 := (hw₁_bd s hs.1).2.2
    have hbd2 := (hw₂_bd s hs.1).2.2
    have hm1_pos : 0 < m₁ s := lt_of_lt_of_le hmmin (hm_lb s hs.1).1
    have hm2_pos : 0 < m₂ s := lt_of_lt_of_le hmmin (hm_lb s hs.1).2
    have ha1_eq : a₁ s = 2 * w₁ 2 s 0 / (m₁ s) ^ 2 := by
      field_simp [ne_of_gt hm1_pos]; linarith
    have ha2_eq : a₂ s = 2 * w₂ 2 s 0 / (m₂ s) ^ 2 := by
      field_simp [ne_of_gt hm2_pos]; linarith
    rw [ha1_eq, ha2_eq]
    have hdiff : 2 * w₁ 2 s 0 / (m₁ s) ^ 2 - 2 * w₂ 2 s 0 / (m₂ s) ^ 2 =
        2 * (w₁ 2 s 0 - w₂ 2 s 0) / (m₁ s) ^ 2 +
          2 * w₂ 2 s 0 * (m₂ s + m₁ s) * (m₂ s - m₁ s) / ((m₁ s) ^ 2 * (m₂ s) ^ 2) := by
      field_simp [ne_of_gt hm1_pos, ne_of_gt hm2_pos]; ring
    rw [hdiff]
    have htri := abs_add_le
      (2 * (w₁ 2 s 0 - w₂ 2 s 0) / (m₁ s) ^ 2)
      (2 * w₂ 2 s 0 * (m₂ s + m₁ s) * (m₂ s - m₁ s) / ((m₁ s) ^ 2 * (m₂ s) ^ 2))
    have ht1 : |2 * (w₁ 2 s 0 - w₂ 2 s 0) / (m₁ s) ^ 2| ≤ (2 / mmin ^ 2) * |w₁ 2 s 0 - w₂ 2 s 0| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (m₁ s) ^ 2)]
      have hsq : mmin ^ 2 ≤ (m₁ s) ^ 2 := sq_le_sq' (by linarith) (hm_lb s hs.1).1
      have hdiv : 2 / (m₁ s) ^ 2 ≤ 2 / mmin ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      calc 2 * |w₁ 2 s 0 - w₂ 2 s 0| / (m₁ s) ^ 2
          = (2 / (m₁ s) ^ 2) * |w₁ 2 s 0 - w₂ 2 s 0| := by ring
        _ ≤ (2 / mmin ^ 2) * |w₁ 2 s 0 - w₂ 2 s 0| :=
          mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
    have ht2 : |2 * w₂ 2 s 0 * (m₂ s + m₁ s) * (m₂ s - m₁ s) / ((m₁ s) ^ 2 * (m₂ s) ^ 2)| ≤
        (4 * Bw * Bm / mmin ^ 4) * |m₁ s - m₂ s| := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by positivity : 0 < (m₁ s) ^ 2 * (m₂ s) ^ 2), abs_sub_comm (m₂ s) (m₁ s)]
      have hw2 : |w₂ 2 s 0| ≤ Bw := (hw_bdd 2 s 0 hs.1 le_rfl).2
      have hmsum : |m₂ s + m₁ s| ≤ 2 * Bm := by
        have h1 := abs_add_le (m₂ s) (m₁ s)
        linarith [(hm_ub s hs).1, (hm_ub s hs).2]
      have hden : mmin ^ 4 ≤ (m₁ s) ^ 2 * (m₂ s) ^ 2 := by
        have h1 : mmin ^ 2 ≤ (m₁ s) ^ 2 := sq_le_sq' (by linarith) (hm_lb s hs.1).1
        have h2 : mmin ^ 2 ≤ (m₂ s) ^ 2 := sq_le_sq' (by linarith) (hm_lb s hs.1).2
        have h3 : mmin ^ 2 * mmin ^ 2 ≤ (m₁ s) ^ 2 * (m₂ s) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        linarith [show mmin ^ 4 = mmin ^ 2 * mmin ^ 2 by ring]
      have hnum : 2 * |w₂ 2 s 0| * |m₂ s + m₁ s| ≤ 4 * Bw * Bm := by
        nlinarith [abs_nonneg (w₂ 2 s 0), abs_nonneg (m₂ s + m₁ s)]
      have hfrac : 2 * |w₂ 2 s 0| * |m₂ s + m₁ s| / ((m₁ s) ^ 2 * (m₂ s) ^ 2) ≤
          4 * Bw * Bm / mmin ^ 4 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      calc 2 * |w₂ 2 s 0| * |m₂ s + m₁ s| * |m₁ s - m₂ s| / ((m₁ s) ^ 2 * (m₂ s) ^ 2)
          = (2 * |w₂ 2 s 0| * |m₂ s + m₁ s| / ((m₁ s) ^ 2 * (m₂ s) ^ 2)) * |m₁ s - m₂ s| := by ring
        _ ≤ (4 * Bw * Bm / mmin ^ 4) * |m₁ s - m₂ s| :=
          mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
    have h1_le : 2 / mmin ^ 2 ≤ La := by
      dsimp [La]
      have : 0 ≤ 4 * Bw * Bm / mmin ^ 4 := by positivity
      linarith
    have h2_le : 4 * Bw * Bm / mmin ^ 4 ≤ La := by
      dsimp [La]
      have : 0 ≤ 2 / mmin ^ 2 := by positivity
      linarith
    nlinarith [abs_nonneg (w₁ 2 s 0 - w₂ 2 s 0), abs_nonneg (m₁ s - m₂ s)]
  -- Define D i t = sup_{u ∈ [0, 1]} |w₁ i t (2(T-t)u) - w₂ i t (2(T-t)u)| and Φ t = |m₁ t - m₂ t| + ∑_i D i t
  let D : Fin 3 → ℝ → ℝ := fun i t =>
    sSup ((fun u => |w₁ i t (2 * (T - t) * u) - w₂ i t (2 * (T - t) * u)|) '' Set.Icc (0 : ℝ) 1)
  let Φ : ℝ → ℝ := fun t => |m₁ t - m₂ t| + ∑ i : Fin 3, D i t
  have hD_cont : ∀ i : Fin 3, ContinuousOn (D i) (Set.Icc 0 T) := by
    intro i
    refine continuousOn_sSup_unit hT ?_
    have hmap : ContinuousOn (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) := Continuous.continuousOn (by fun_prop)
    have hmapsTo : Set.MapsTo (fun p : ℝ × ℝ => (p.1, 2 * (T - p.1) * p.2))
        (Set.Icc 0 T ×ˢ Set.Icc 0 1) (Set.Ici 0 ×ˢ Set.Ici 0) := by
      rintro ⟨t, u⟩ ⟨ht, hu⟩
      exact ⟨ht.1, mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) hu.1⟩
    exact ((hw₁_cont i).comp hmap hmapsTo).sub ((hw₂_cont i).comp hmap hmapsTo) |>.abs
  have hD_le : ∀ (i : Fin 3) (t x : ℝ), t ∈ Set.Icc 0 T → 0 ≤ x → x ≤ 2 * (T - t) →
      |w₁ i t x - w₂ i t x| ≤ D i t := by
    intro i t x ht hx0 hxle
    have hcont_u : ContinuousOn (fun u => |w₁ i t (2 * (T - t) * u) - w₂ i t (2 * (T - t) * u)|)
        (Set.Icc 0 1) := by
      have hmap : ContinuousOn (fun u : ℝ => (t, 2 * (T - t) * u)) (Set.Icc 0 1) :=
        Continuous.continuousOn (by fun_prop)
      have hmapsTo : Set.MapsTo (fun u : ℝ => (t, 2 * (T - t) * u))
          (Set.Icc 0 1) (Set.Ici 0 ×ˢ Set.Ici 0) := by
        intro u hu; exact ⟨ht.1, mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) hu.1⟩
      exact ((hw₁_cont i).comp hmap hmapsTo).sub ((hw₂_cont i).comp hmap hmapsTo) |>.abs
    have hbdd : BddAbove ((fun u => |w₁ i t (2 * (T - t) * u) - w₂ i t (2 * (T - t) * u)|) ''
        Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn hcont_u).bddAbove
    by_cases hTt : t = T
    · subst hTt
      have hx_eq : x = 0 := by linarith
      subst hx_eq
      refine le_csSup hbdd ⟨0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
      simp
    · have hpos : 0 < 2 * (T - t) := by
        have : t < T := lt_of_le_of_ne ht.2 hTt
        linarith
      refine le_csSup hbdd ⟨x / (2 * (T - t)),
        ⟨div_nonneg hx0 (le_of_lt hpos), (div_le_one hpos).mpr hxle⟩, ?_⟩
      dsimp only
      rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
  have hD_nn : ∀ (i : Fin 3) (t : ℝ), t ∈ Set.Icc 0 T → 0 ≤ D i t := by
    intro i t ht
    have h0 := hD_le i t 0 ht le_rfl (by linarith [ht.2])
    exact le_trans (abs_nonneg _) h0
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) := by
    refine ((hm₁_cont.mono (fun t ht => ht.1)).sub (hm₂_cont.mono (fun t ht => ht.1))).abs.add ?_
    exact continuousOn_finsetSum _ (fun i _ => hD_cont i)
  have hΦ_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ Φ t := fun t ht =>
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => hD_nn i t ht))
  -- Grönwall constant C_lip
  set C_lip : ℝ := (amax + δ + La * Bm) + 3 * (2 * δ + 6 * amax + 18 * Bw * La) + 1
  have hClip_pos : 0 < C_lip := by
    have hamax_pos : 0 < amax := lt_of_lt_of_le hamin_pos (ha₁_bnd 0 le_rfl).1 |>.trans_le (ha₁_bnd 0 le_rfl).2
    positivity
  refine ⟨4 * La * Real.exp (C_lip * T), by positivity, ?_⟩
  intro ε₀ hε₀ hm0 hw0
  -- Prove Φ t ≤ 4 * ε₀ + C_lip * ∫_0^t Φ s ds for all t ∈ [0, T]
  have hgron_step : ∀ t ∈ Set.Icc 0 T, Φ t ≤ 4 * ε₀ + C_lip * ∫ s in (0 : ℝ)..t, Φ s := by
    intro t ht
    have hint_Φ : IntervalIntegrable Φ volume 0 t :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    -- Bound |m₁ t - m₂ t|
    have hm_bound : |m₁ t - m₂ t| ≤ ε₀ + (amax + δ + La * Bm) * ∫ s in (0 : ℝ)..t, Φ s := by
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun u => m₁ u - m₂ u)
            (((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ)) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        exact (hm₁_ode s hs.1).sub (hm₂_ode s hs.1)
      have hint_m : IntervalIntegrable
          (fun s => ((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ)) volume 0 t := by
        have hsub : Set.Icc 0 t ⊆ Set.Ici 0 := fun s hs => hs.1
        refine ((((ha₁_cont.mono hsub).add continuousOn_const).mul (hm₁_cont.mono hsub)).sub
          continuousOn_const).sub
          ((((ha₂_cont.mono hsub).add continuousOn_const).mul (hm₂_cont.mono hsub)).sub
            continuousOn_const) |>.intervalIntegrable_of_Icc ht.1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_m
      have hdiff_eq : m₁ t - m₂ t = (m₁ 0 - m₂ 0) +
          ∫ s in (0 : ℝ)..t, (((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ)) := by linarith
      rw [hdiff_eq]
      refine (abs_add_le _ _).trans (add_le_add hm0 ?_)
      have hint_abs : |∫ s in (0 : ℝ)..t, (((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ))| ≤
          ∫ s in (0 : ℝ)..t, |((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ)| :=
        intervalIntegral.abs_integral_le_integral_abs ht.1
      refine hint_abs.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 hint_m.abs (hint_Φ.const_mul _) (fun s hs => ?_)
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, le_trans hs.2 ht.2⟩
      have hrew : ((a₁ s + δ) * m₁ s - κ) - ((a₂ s + δ) * m₂ s - κ) =
          (a₁ s + δ) * (m₁ s - m₂ s) + (a₁ s - a₂ s) * m₂ s := by ring
      rw [hrew]
      have h1 := abs_add_le ((a₁ s + δ) * (m₁ s - m₂ s)) ((a₁ s - a₂ s) * m₂ s)
      have ha1_pos_d : 0 < a₁ s + δ := by linarith [(ha₁_bnd s hs.1).1]
      rw [abs_mul, abs_mul, abs_of_pos ha1_pos_d] at h1
      have ha1_le : a₁ s + δ ≤ amax + δ := by linarith [(ha₁_bnd s hs.1).2]
      have ha_diff := ha_lip s hsT
      have hw2_le : |w₁ 2 s 0 - w₂ 2 s 0| ≤ D 2 s := hD_le 2 s 0 hsT le_rfl (by linarith [hsT.2])
      have hD2_le_Φ : |w₁ 2 s 0 - w₂ 2 s 0| + |m₁ s - m₂ s| ≤ Φ s := by
        dsimp [Φ]
        have hsum : D 2 s ≤ ∑ i : Fin 3, D i s :=
          Finset.single_le_sum (fun i _ => hD_nn i s hsT) (Finset.mem_univ 2)
        linarith
      have hm_le_Φ : |m₁ s - m₂ s| ≤ Φ s := by
        dsimp [Φ]
        linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hD_nn i s hsT)]
      have hterm1 : (a₁ s + δ) * |m₁ s - m₂ s| ≤ (amax + δ) * Φ s :=
        mul_le_mul ha1_le hm_le_Φ (abs_nonneg _) (by linarith)
      have hterm2 : |a₁ s - a₂ s| * |m₂ s| ≤ (La * Bm) * Φ s := by
        have h1' : |a₁ s - a₂ s| ≤ La * Φ s := ha_diff.trans (mul_le_mul_of_nonneg_left hD2_le_Φ (le_of_lt hLa_pos))
        have h2' : |m₂ s| ≤ Bm := (hm_ub s hsT).2
        have h3' := mul_le_mul h1' h2' (abs_nonneg _) (mul_nonneg (le_of_lt hLa_pos) (hΦ_nn s hsT))
        linarith
      have hsum_coef : (amax + δ) * Φ s + (La * Bm) * Φ s = (amax + δ + La * Bm) * Φ s := by ring
      linarith
    -- Bound each D i t
    have hD_bound : ∀ i : Fin 3,
        D i t ≤ ε₀ + (2 * δ + 6 * amax + 18 * Bw * La) * ∫ s in (0 : ℝ)..t, Φ s := by
      intro i
      refine csSup_le ⟨|w₁ i t (2 * (T - t) * 0) - w₂ i t (2 * (T - t) * 0)|,
        ⟨0, Set.left_mem_Icc.mpr zero_le_one, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      set x : ℝ := 2 * (T - t) * u
      have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (by norm_num) (by linarith [ht.2])) hu.1
      have hxle : x ≤ 2 * (T - t) := by
        have : 2 * (T - t) * u ≤ 2 * (T - t) * 1 :=
          mul_le_mul_of_nonneg_left hu.2 (by linarith [ht.2])
        linarith
      have hsp_nn : 0 ≤ speedVal i := by fin_cases i <;> norm_num [speedVal]
      have hsp_le : speedVal i ≤ 2 := by fin_cases i <;> norm_num [speedVal]
      have hx0_mem : x + speedVal i * t ∈ Set.Icc 0 (2 * T) :=
        ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩
      have htr1 := hw₁_tr i t x ht.1 hx0
      have htr2 := hw₂_tr i t x ht.1 hx0
      let g₁ : ℝ → ℝ := fun s =>
        2 * δ * w₁ i s (x + speedVal i * (t - s)) -
          a₁ s * ∑ j : Fin 3, matB i j * w₁ j s (x + speedVal i * (t - s))
      let g₂ : ℝ → ℝ := fun s =>
        2 * δ * w₂ i s (x + speedVal i * (t - s)) -
          a₂ s * ∑ j : Fin 3, matB i j * w₂ j s (x + speedVal i * (t - s))
      have hcont_g1 : ContinuousOn g₁ (Set.Icc 0 t) := by
        have hmap : ContinuousOn (fun s : ℝ => (s, x + speedVal i * (t - s))) (Set.Icc 0 t) :=
          Continuous.continuousOn (by fun_prop)
        have hmapsTo : Set.MapsTo (fun s : ℝ => (s, x + speedVal i * (t - s)))
            (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) := fun s hs =>
          ⟨hs.1, add_nonneg hx0 (mul_nonneg hsp_nn (by linarith [hs.2]))⟩
        refine (continuousOn_const.mul ((hw₁_cont i).comp hmap hmapsTo)).sub ?_
        refine (ha₁_cont.mono (fun s hs => hs.1)).mul ?_
        exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((hw₁_cont j).comp hmap hmapsTo))
      have hcont_g2 : ContinuousOn g₂ (Set.Icc 0 t) := by
        have hmap : ContinuousOn (fun s : ℝ => (s, x + speedVal i * (t - s))) (Set.Icc 0 t) :=
          Continuous.continuousOn (by fun_prop)
        have hmapsTo : Set.MapsTo (fun s : ℝ => (s, x + speedVal i * (t - s)))
            (Set.Icc 0 t) (Set.Ici 0 ×ˢ Set.Ici 0) := fun s hs =>
          ⟨hs.1, add_nonneg hx0 (mul_nonneg hsp_nn (by linarith [hs.2]))⟩
        refine (continuousOn_const.mul ((hw₂_cont i).comp hmap hmapsTo)).sub ?_
        refine (ha₂_cont.mono (fun s hs => hs.1)).mul ?_
        exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul ((hw₂_cont j).comp hmap hmapsTo))
      have hint_g1 : IntervalIntegrable g₁ volume 0 t := hcont_g1.intervalIntegrable_of_Icc ht.1
      have hint_g2 : IntervalIntegrable g₂ volume 0 t := hcont_g2.intervalIntegrable_of_Icc ht.1
      have hdiff_w : w₁ i t x - w₂ i t x =
          (w₁ i 0 (x + speedVal i * t) - w₂ i 0 (x + speedVal i * t)) +
            ∫ s in (0 : ℝ)..t, (g₁ s - g₂ s) := by
        rw [htr1, htr2, intervalIntegral.integral_sub hint_g1 hint_g2]
        ring
      rw [hdiff_w]
      refine (abs_add_le _ _).trans (add_le_add (hw0 i _ hx0_mem) ?_)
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
          2 * δ * (w₁ i s y - w₂ i s y) -
            a₁ s * (∑ j : Fin 3, matB i j * (w₁ j s y - w₂ j s y)) -
            (a₁ s - a₂ s) * (∑ j : Fin 3, matB i j * w₂ j s y) := by
        dsimp [g₁, g₂, y]
        simp only [Fin.sum_univ_three]
        ring
      rw [hrew]
      have htri1 := abs_sub (2 * δ * (w₁ i s y - w₂ i s y) -
          a₁ s * ∑ j : Fin 3, matB i j * (w₁ j s y - w₂ j s y))
        ((a₁ s - a₂ s) * ∑ j : Fin 3, matB i j * w₂ j s y)
      have htri2 := abs_sub (2 * δ * (w₁ i s y - w₂ i s y))
        (a₁ s * ∑ j : Fin 3, matB i j * (w₁ j s y - w₂ j s y))
      -- Term 1: 2 δ |w₁ i s y - w₂ i s y| ≤ 2 δ Φ s
      have hT1 : |2 * δ * (w₁ i s y - w₂ i s y)| ≤ 2 * δ * Φ s := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h1 := hD_le i s y hsT hy0 hyle
        have h2 : D i s ≤ ∑ j : Fin 3, D j s :=
          Finset.single_le_sum (fun j _ => hD_nn j s hsT) (Finset.mem_univ i)
        dsimp [Φ]; linarith [abs_nonneg (m₁ s - m₂ s)]
      -- Term 2: |a₁ s * ∑_j B_{ij} (w₁ j - w₂ j)| ≤ 6 amax Φ s
      have hT2 : |a₁ s * ∑ j : Fin 3, matB i j * (w₁ j s y - w₂ j s y)| ≤ 6 * amax * Φ s := by
        rw [abs_mul, abs_of_pos (lt_of_lt_of_le hamin_pos (ha₁_bnd s hs.1).1)]
        have hsum_le : |∑ j : Fin 3, matB i j * (w₁ j s y - w₂ j s y)| ≤ 6 * Φ s := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∑ j : Fin 3, |matB i j * (w₁ j s y - w₂ j s y)| ≤
              ∑ j : Fin 3, 6 * D j s := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hB_row j) (hD_le j s y hsT hy0 hyle) (abs_nonneg _) (by norm_num)
          rw [← Finset.mul_sum] at hterm
          dsimp [Φ]; linarith [abs_nonneg (m₁ s - m₂ s)]
        have hmul := mul_le_mul (ha₁_bnd s hs.1).2 hsum_le (abs_nonneg _)
          (le_trans (le_of_lt hamin_pos) ((ha₁_bnd s hs.1).1.trans (ha₁_bnd s hs.1).2))
        linarith
      -- Term 3: |(a₁ s - a₂ s) * ∑_j B_{ij} w₂ j| ≤ 18 Bw La Φ s
      have hT3 : |(a₁ s - a₂ s) * ∑ j : Fin 3, matB i j * w₂ j s y| ≤ 18 * Bw * La * Φ s := by
        rw [abs_mul]
        have hsum_w2 : |∑ j : Fin 3, matB i j * w₂ j s y| ≤ 18 * Bw := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm : ∑ j : Fin 3, |matB i j * w₂ j s y| ≤ ∑ _j : Fin 3, 6 * Bw := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (hB_row j) (hw_bdd j s y hs.1 hy0).2 (abs_nonneg _) (by norm_num)
          simpa using hterm.trans (le_of_eq (by norm_num; ring))
        have ha_le : |a₁ s - a₂ s| ≤ La * Φ s := by
          refine (ha_lip s hsT).trans (mul_le_mul_of_nonneg_left ?_ (le_of_lt hLa_pos))
          have h1 := hD_le 2 s 0 hsT le_rfl (by linarith [hsT.2])
          have h2 : D 2 s ≤ ∑ j : Fin 3, D j s :=
            Finset.single_le_sum (fun j _ => hD_nn j s hsT) (Finset.mem_univ 2)
          dsimp [Φ]; linarith
        have hmul := mul_le_mul ha_le hsum_w2 (abs_nonneg _)
          (mul_nonneg (le_of_lt hLa_pos) (hΦ_nn s hsT))
        linarith
      linarith
    have hsum_D : ∑ i : Fin 3, D i t ≤
        3 * ε₀ + 3 * (2 * δ + 6 * amax + 18 * Bw * La) * ∫ s in (0 : ℝ)..t, Φ s := by
      have h0 := hD_bound 0
      have h1 := hD_bound 1
      have h2 := hD_bound 2
      simp only [Fin.sum_univ_three]
      linarith
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, Φ s :=
      intervalIntegral.integral_nonneg ht.1 (fun s hs => hΦ_nn s ⟨hs.1, le_trans hs.2 ht.2⟩)
    dsimp [Φ, C_lip]
    linarith
  have hgron := gronwall_integral Φ T C_lip (4 * ε₀) hT (le_of_lt hClip_pos) (by linarith)
    hΦ_cont hΦ_nn hgron_step
  intro t ht
  have hΦ_t := hgron t ht
  have hexp_le : Real.exp (C_lip * t) ≤ Real.exp (C_lip * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (le_of_lt hClip_pos))
  have ha_t := ha_lip t ht
  have h1 := hD_le 2 t 0 ht le_rfl (by linarith [ht.2])
  have h2 : D 2 t ≤ ∑ j : Fin 3, D j t :=
    Finset.single_le_sum (fun j _ => hD_nn j t ht) (Finset.mem_univ 2)
  have hsum_le : |w₁ 2 t 0 - w₂ 2 t 0| + |m₁ t - m₂ t| ≤ Φ t := by dsimp [Φ]; linarith
  calc |a₁ t - a₂ t|
      ≤ La * (|w₁ 2 t 0 - w₂ 2 t 0| + |m₁ t - m₂ t|) := ha_t
    _ ≤ La * Φ t := mul_le_mul_of_nonneg_left hsum_le (le_of_lt hLa_pos)
    _ ≤ La * (4 * ε₀ * Real.exp (C_lip * t)) := mul_le_mul_of_nonneg_left hΦ_t (le_of_lt hLa_pos)
    _ ≤ La * (4 * ε₀ * Real.exp (C_lip * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by linarith)) (le_of_lt hLa_pos)
    _ = 4 * La * Real.exp (C_lip * T) * ε₀ := by ring

/-- Target 02 (§2.3, Theorem 1.1): Continuous integral Grönwall inequality, Laplace transform
uniqueness from both arithmetic grids `{k r₀}_{k ≥ 1}` and nondegenerate open intervals
`(r₁, r₂) ⊆ (0, ∞)`, quantitative causal stability on `Δ_T`, and global nonparametric
two-diploid identifiability of continuous positive coalescence rates `a(t)`. -/
theorem t02_two_diploid_causal_identifiability :
    (∀ (Φ : ℝ → ℝ) (T C δ₀ : ℝ), 0 ≤ T → 0 ≤ C → 0 ≤ δ₀ →
      ContinuousOn Φ (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc 0 T, 0 ≤ Φ t) →
      (∀ t ∈ Set.Icc 0 T, Φ t ≤ δ₀ + C * ∫ s in (0 : ℝ)..t, Φ s) →
      ∀ t ∈ Set.Icc 0 T, Φ t ≤ δ₀ * Real.exp (C * t)) ∧
    (∀ (w₁ w₂ : ℝ → ℝ) (C c r₀ : ℝ), 0 < c → 0 < r₀ →
      ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x))) →
      (∀ x : ℝ, 0 ≤ x → |w₂ x| ≤ C * Real.exp (-(c * x))) →
      (∀ k : ℕ, laplaceReal w₁ (((k : ℝ) + 1) * r₀) = laplaceReal w₂ (((k : ℝ) + 1) * r₀)) →
      ∀ x : ℝ, 0 ≤ x → w₁ x = w₂ x) ∧
    (∀ (w₁ w₂ : ℝ → ℝ) (C c r₁ r₂ : ℝ), 0 < c → 0 < r₁ → r₁ < r₂ →
      ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x))) →
      (∀ x : ℝ, 0 ≤ x → |w₂ x| ≤ C * Real.exp (-(c * x))) →
      (∀ r ∈ Set.Ioo r₁ r₂, laplaceReal w₁ r = laplaceReal w₂ r) →
      ∀ x : ℝ, 0 ≤ x → w₁ x = w₂ x) ∧
    (∀ (a₁ a₂ m₁ m₂ : ℝ → ℝ) (w₁ w₂ : Fin 3 → ℝ → ℝ → ℝ)
      (κ δ amin amax mmin Bw T : ℝ),
      0 < κ → 0 ≤ δ → 0 < mmin → 0 ≤ Bw → 0 ≤ T →
      ContinuousOn a₁ (Set.Ici 0) → ContinuousOn a₂ (Set.Ici 0) →
      ContinuousOn m₁ (Set.Ici 0) → ContinuousOn m₂ (Set.Ici 0) →
      IsBoundedPos a₁ amin amax → IsBoundedPos a₂ amin amax →
      (∀ t : ℝ, 0 ≤ t → mmin ≤ m₁ t ∧ mmin ≤ m₂ t) →
      SatisfiesMeanODE a₁ (fun _ => κ) (fun _ => δ) m₁ →
      SatisfiesMeanODE a₂ (fun _ => κ) (fun _ => δ) m₂ →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x → |w₁ i t x| ≤ Bw ∧ |w₂ i t x| ≤ Bw) →
      SatisfiesInwardTransport a₁ (fun _ => δ) w₁ →
      SatisfiesInwardTransport a₂ (fun _ => δ) w₂ →
      SatisfiesBoundaryTrace a₁ m₁ w₁ →
      SatisfiesBoundaryTrace a₂ m₂ w₂ →
      ∃ C_T : ℝ, 0 < C_T ∧
        ∀ ε₀ : ℝ, 0 ≤ ε₀ →
          |m₁ 0 - m₂ 0| ≤ ε₀ →
          (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 (2 * T), |w₁ i 0 x - w₂ i 0 x| ≤ ε₀) →
          ∀ t ∈ Set.Icc 0 T, |a₁ t - a₂ t| ≤ C_T * ε₀) ∧
    (∀ (a₁ a₂ m₁ m₂ : ℝ → ℝ) (w₁ w₂ : Fin 3 → ℝ → ℝ → ℝ)
      (κ δ amin amax mmin C c : ℝ),
      0 < κ → 0 ≤ δ → 0 < mmin → 0 < c →
      ContinuousOn a₁ (Set.Ici 0) → ContinuousOn a₂ (Set.Ici 0) →
      ContinuousOn m₁ (Set.Ici 0) → ContinuousOn m₂ (Set.Ici 0) →
      IsBoundedPos a₁ amin amax → IsBoundedPos a₂ amin amax →
      (∀ t : ℝ, 0 ≤ t → mmin ≤ m₁ t ∧ mmin ≤ m₂ t) →
      SatisfiesMeanODE a₁ (fun _ => κ) (fun _ => δ) m₁ →
      SatisfiesMeanODE a₂ (fun _ => κ) (fun _ => δ) m₂ →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ContinuousOn (fun p : ℝ × ℝ => w₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
      (∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
        |w₁ i t x| ≤ C * Real.exp (-(c * x)) ∧ |w₂ i t x| ≤ C * Real.exp (-(c * x))) →
      SatisfiesInwardTransport a₁ (fun _ => δ) w₁ →
      SatisfiesInwardTransport a₂ (fun _ => δ) w₂ →
      SatisfiesBoundaryTrace a₁ m₁ w₁ →
      SatisfiesBoundaryTrace a₂ m₂ w₂ →
      m₁ 0 = m₂ 0 →
      ((∃ r₀ : ℝ, 0 < r₀ ∧
          ∀ i : Fin 3, ∀ k : ℕ,
            laplaceReal (w₁ i 0) (((k : ℝ) + 1) * r₀) =
            laplaceReal (w₂ i 0) (((k : ℝ) + 1) * r₀)) ∨
        (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
          ∀ i : Fin 3, ∀ r ∈ Set.Ioo r₁ r₂,
            laplaceReal (w₁ i 0) r = laplaceReal (w₂ i 0) r)) →
      ∀ t : ℝ, 0 ≤ t → a₁ t = a₂ t) := by
  have hlap_sub : ∀ (w₁ w₂ : ℝ → ℝ) (C c r : ℝ), 0 < c → 0 < r →
      ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x))) →
      (∀ x : ℝ, 0 ≤ x → |w₂ x| ≤ C * Real.exp (-(c * x))) →
      laplaceReal (fun x => w₁ x - w₂ x) r = laplaceReal w₁ r - laplaceReal w₂ r := by
    intro w₁ w₂ C c r hc hr hw1_c hw2_c hw1_b hw2_b
    have hint : ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 0) →
        (∀ x : ℝ, 0 ≤ x → |w x| ≤ C * Real.exp (-(c * x))) →
        IntegrableOn (fun x => Real.exp (-(r * x)) * w x) (Set.Ioi 0) volume := by
      intro w hwc hwb
      have hdom := (integrableOn_exp_neg_mul (r + c) (by linarith)).const_mul |C|
      have hmeas : AEStronglyMeasurable (fun x => Real.exp (-(r * x)) * w x)
          (volume.restrict (Set.Ioi 0)) :=
        ((Continuous.continuousOn (by fun_prop)).mul (hwc.mono (fun x hx => le_of_lt hx))).aestronglyMeasurable
          measurableSet_Ioi
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(r * x)) * Real.exp (-(c * x)) = Real.exp (-((r + c) * x)) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-(r * x)) * |w x|
          ≤ Real.exp (-(r * x)) * (|C| * Real.exp (-(c * x))) :=
            mul_le_mul_of_nonneg_left ((hwb x hx0).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Real.exp_pos _))))
              (le_of_lt (Real.exp_pos _))
        _ = |C| * Real.exp (-((r + c) * x)) := by rw [← hexp]; ring
    unfold laplaceReal
    have heq : (fun x => Real.exp (-(r * x)) * (w₁ x - w₂ x)) =
        (fun x => Real.exp (-(r * x)) * w₁ x - Real.exp (-(r * x)) * w₂ x) := by ext x; ring
    rw [heq, integral_sub (hint w₁ hw1_c hw1_b) (hint w₂ hw2_c hw2_b)]
  have hArith : ∀ (w₁ w₂ : ℝ → ℝ) (C c r₀ : ℝ), 0 < c → 0 < r₀ →
      ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x))) →
      (∀ x : ℝ, 0 ≤ x → |w₂ x| ≤ C * Real.exp (-(c * x))) →
      (∀ k : ℕ, laplaceReal w₁ (((k : ℝ) + 1) * r₀) = laplaceReal w₂ (((k : ℝ) + 1) * r₀)) →
      ∀ x : ℝ, 0 ≤ x → w₁ x = w₂ x := by
    intro w₁ w₂ C c r₀ hc hr₀ hw1_c hw2_c hw1_b hw2_b heq x hx
    have h0 := laplace_zero_arith (d := fun u => w₁ u - w₂ u) (M := 2 * |C|) hc hr₀
      (hw1_c.sub hw2_c)
      (fun u hu => by
        have h1 := abs_sub (w₁ u) (w₂ u)
        have h2 := hw1_b u hu
        have h3 := hw2_b u hu
        have hC : C ≤ |C| := le_abs_self C
        have hexp_nn : 0 ≤ Real.exp (-(c * u)) := le_of_lt (Real.exp_pos _)
        nlinarith)
      (fun k => by
        rw [hlap_sub w₁ w₂ C c _ hc (by positivity) hw1_c hw2_c hw1_b hw2_b, heq k, sub_self])
      x hx
    linarith
  have hIoo : ∀ (w₁ w₂ : ℝ → ℝ) (C c r₁ r₂ : ℝ), 0 < c → 0 < r₁ → r₁ < r₂ →
      ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x))) →
      (∀ x : ℝ, 0 ≤ x → |w₂ x| ≤ C * Real.exp (-(c * x))) →
      (∀ r ∈ Set.Ioo r₁ r₂, laplaceReal w₁ r = laplaceReal w₂ r) →
      ∀ x : ℝ, 0 ≤ x → w₁ x = w₂ x := by
    intro w₁ w₂ C c r₁ r₂ hc hr₁ h12 hw1_c hw2_c hw1_b hw2_b heq x hx
    have h0 := laplace_zero_Ioo (d := fun u => w₁ u - w₂ u) (M := 2 * |C|) hc hr₁ h12
      (hw1_c.sub hw2_c)
      (fun u hu => by
        have h1 := abs_sub (w₁ u) (w₂ u)
        have h2 := hw1_b u hu
        have h3 := hw2_b u hu
        have hC : C ≤ |C| := le_abs_self C
        have hexp_nn : 0 ≤ Real.exp (-(c * u)) := le_of_lt (Real.exp_pos _)
        nlinarith)
      (fun r hr => by
        rw [hlap_sub w₁ w₂ C c r hc (lt_trans hr₁ hr.1) hw1_c hw2_c hw1_b hw2_b, heq r hr, sub_self])
      x hx
    linarith
  refine ⟨gronwall_integral, hArith, hIoo, two_diploid_causal_stability, ?_⟩
  intro a₁ a₂ m₁ m₂ w₁ w₂ κ δ amin amax mmin C c hκ hδ hmmin hc
    ha₁_c ha₂_c hm₁_c hm₂_c ha₁ ha₂ hm_lb hm₁_ode hm₂_ode hw₁_c hw₂_c hw_bdd
    hw₁_tr hw₂_tr hw₁_bd hw₂_bd hm0 hobs t ht
  have hw0_eq : ∀ i : Fin 3, ∀ x : ℝ, 0 ≤ x → w₁ i 0 x = w₂ i 0 x := by
    intro i x hx
    have hc1 : ContinuousOn (w₁ i 0) (Set.Ici 0) :=
      (hw₁_c i).comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨le_rfl, hu⟩)
    have hc2 : ContinuousOn (w₂ i 0) (Set.Ici 0) :=
      (hw₂_c i).comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨le_rfl, hu⟩)
    rcases hobs with ⟨r₀, hr₀, hgrid⟩ | ⟨r₁, r₂, hr₁, h12, hint⟩
    · exact hArith (w₁ i 0) (w₂ i 0) C c r₀ hc hr₀ hc1 hc2
        (fun u hu => (hw_bdd i 0 u le_rfl hu).1) (fun u hu => (hw_bdd i 0 u le_rfl hu).2) (hgrid i) x hx
    · exact hIoo (w₁ i 0) (w₂ i 0) C c r₁ r₂ hc hr₁ h12 hc1 hc2
        (fun u hu => (hw_bdd i 0 u le_rfl hu).1) (fun u hu => (hw_bdd i 0 u le_rfl hu).2) (hint i) x hx
  have hw_unif : ∀ i : Fin 3, ∀ s x : ℝ, 0 ≤ s → 0 ≤ x → |w₁ i s x| ≤ |C| ∧ |w₂ i s x| ≤ |C| := by
    intro i s x hs hx
    have hexp_le : Real.exp (-(c * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hC_le : C * Real.exp (-(c * x)) ≤ |C| := by
      calc C * Real.exp (-(c * x))
          ≤ |C| * Real.exp (-(c * x)) := mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Real.exp_pos _))
        _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg C)
        _ = |C| := mul_one _
    have hb := hw_bdd i s x hs hx
    exact ⟨hb.1.trans hC_le, hb.2.trans hC_le⟩
  obtain ⟨C_T, _, hstab⟩ := two_diploid_causal_stability a₁ a₂ m₁ m₂ w₁ w₂ κ δ amin amax mmin |C| t
    hκ hδ hmmin (abs_nonneg C) ht ha₁_c ha₂_c hm₁_c hm₂_c ha₁ ha₂ hm_lb hm₁_ode hm₂_ode
    hw₁_c hw₂_c hw_unif hw₁_tr hw₂_tr hw₁_bd hw₂_bd
  have hzero := hstab 0 le_rfl (by simp [hm0])
    (fun i x hx => by simp [hw0_eq i x hx.1]) t ⟨ht, le_rfl⟩
  rw [mul_zero] at hzero
  have : |a₁ t - a₂ t| = 0 := le_antisymm hzero (abs_nonneg _)
  linarith [abs_eq_zero.mp this]

end TwoLocusContrasts
