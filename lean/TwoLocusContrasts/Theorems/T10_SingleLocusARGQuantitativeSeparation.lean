-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic
public import TwoLocusContrasts.Theorems.T09_SingleLocusPerturbationAndMomentInvariance

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

/-! ### Part 1: Explicit Derivative Bounds on `[3/4, 5/4]²` -/

private lemma t10_box_derivative_bounds (u f : ℝ)
    (hu_lo : 3 / 4 ≤ u) (hu_hi : u ≤ 5 / 4) (hf_lo : 3 / 4 ≤ f) (_hf_hi : f ≤ 5 / 4) :
    |1 / f ^ 2| + |-(2 * u / f ^ 3)| ≤ 16 / 9 + 160 / 27 ∧
    (16 / 9 + 160 / 27 : ℝ) < 8 ∧
    |2 * u / f ^ 3| + |-(3 * u ^ 2 / f ^ 4)| ≤ 160 / 27 + 400 / 27 ∧
    (160 / 27 + 400 / 27 : ℝ) < 21 := by
  have hu_pos : 0 < u := by linarith
  have hf_pos : 0 < f := by linarith
  have hf2_ge : (9 / 16 : ℝ) ≤ f ^ 2 := by nlinarith
  have hf3_ge : (27 / 64 : ℝ) ≤ f ^ 3 := by nlinarith
  have hf4_ge : (81 / 256 : ℝ) ≤ f ^ 4 := by nlinarith
  have hu2_le : u ^ 2 ≤ 25 / 16 := by nlinarith
  have h1 : |1 / f ^ 2| ≤ 16 / 9 := by
    rw [abs_of_pos (by positivity)]
    have hdiv : 1 / f ^ 2 ≤ 1 / (9 / 16 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hf2_ge
    linarith
  have h2 : |2 * u / f ^ 3| ≤ 160 / 27 := by
    rw [abs_of_pos (by positivity)]
    have hdiv : 2 * u / f ^ 3 ≤ (2 * (5 / 4 : ℝ)) / (27 / 64 : ℝ) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hf3_ge
    linarith
  have h3 : |3 * u ^ 2 / f ^ 4| ≤ 400 / 27 := by
    rw [abs_of_pos (by positivity)]
    have hdiv : 3 * u ^ 2 / f ^ 4 ≤ (3 * (25 / 16 : ℝ)) / (81 / 256 : ℝ) :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) hf4_ge
    linarith
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · rw [abs_neg]; linarith
  · rw [abs_neg]; linarith

/-! ### Part 2: Quantitative `12 ε γ` Separation via Direct Algebraic Identity -/

private lemma t10_pointwise_separation_error
    {a b du df η ε : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ η) (hb0 : 0 ≤ b) (hb : b ≤ η)
    (hdu : |du| ≤ 1) (hdf : |df| ≤ 1)
    (hη0 : 0 < η) (hη : η ≤ 1 / 8) (hε0 : 0 < ε) (hε : ε ≤ η) :
    let u₀ : ℝ := 1 + a
    let f₀ : ℝ := 1 + b
    let u_neg : ℝ := u₀ - ε * du
    let u_pos : ℝ := u₀ + ε * du
    let f_neg : ℝ := f₀ - ε * df
    let f_pos : ℝ := f₀ + ε * df
    |(u_neg / f_neg) ^ 2 - (u_pos / f_pos) ^ 2 - 4 * ε * (df - du)| ≤ 268 * ε * η := by
  intro u₀ f₀ u_neg u_pos f_neg f_pos
  have hf_neg_ge : 3 / 4 ≤ f_neg := by
    dsimp only [f_neg, f₀]
    have h1 := (abs_le.mp hdf).2
    nlinarith
  have hf_pos_ge : 3 / 4 ≤ f_pos := by
    dsimp only [f_pos, f₀]
    have h1 := (abs_le.mp hdf).1
    nlinarith
  have hf_neg_ne : f_neg ≠ 0 := by linarith
  have hf_pos_ne : f_pos ≠ 0 := by linarith
  have hprod_ge : (81 / 256 : ℝ) ≤ (f_neg * f_pos) ^ 2 := by
    have h1 : (9 / 16 : ℝ) ≤ f_neg * f_pos := by nlinarith
    nlinarith
  have hident : (u_neg / f_neg) ^ 2 - (u_pos / f_pos) ^ 2 - 4 * ε * (df - du) =
      4 * ε * ((u₀ * df - f₀ * du) * (u₀ * f₀ - ε ^ 2 * du * df) -
        (df - du) * (f_neg * f_pos) ^ 2) / (f_neg * f_pos) ^ 2 := by
    have hprod_ne : (f_neg * f_pos) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hprod_ne]
    have h1 : ((u_neg / f_neg) ^ 2 - (u_pos / f_pos) ^ 2) * (f_neg * f_pos) ^ 2 =
        (u_neg * f_pos) ^ 2 - (u_pos * f_neg) ^ 2 := by
      field_simp [hf_neg_ne, hf_pos_ne]
    calc ((u_neg / f_neg) ^ 2 - (u_pos / f_pos) ^ 2 - 4 * ε * (df - du)) * (f_neg * f_pos) ^ 2
        = ((u_neg / f_neg) ^ 2 - (u_pos / f_pos) ^ 2) * (f_neg * f_pos) ^ 2 -
            4 * ε * (df - du) * (f_neg * f_pos) ^ 2 := by ring
      _ = ((u_neg * f_pos) ^ 2 - (u_pos * f_neg) ^ 2) - 4 * ε * (df - du) * (f_neg * f_pos) ^ 2 := by
          rw [h1]
      _ = 4 * ε * ((u₀ * df - f₀ * du) * (u₀ * f₀ - ε ^ 2 * du * df) -
            (df - du) * (f_neg * f_pos) ^ 2) := by
          have hsq : (u_neg * f_pos) ^ 2 - (u_pos * f_neg) ^ 2 =
              4 * ε * ((u₀ * df - f₀ * du) * (u₀ * f₀ - ε ^ 2 * du * df)) := by
            dsimp only [u_neg, u_pos, f_neg, f_pos]; ring
          rw [hsq]; ring
  rw [hident, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_of_pos hε0, abs_of_pos (by linarith : 0 < (f_neg * f_pos) ^ 2)]
  set N : ℝ := (u₀ * df - f₀ * du) * (u₀ * f₀ - ε ^ 2 * du * df) - (df - du) * (f_neg * f_pos) ^ 2
  have hN_le : |N| ≤ 21 * η := by
    have hA_eq : u₀ * df - f₀ * du = (df - du) + (a * df - b * du) := by
      dsimp only [u₀, f₀]; ring
    have hB_eq : u₀ * f₀ - ε ^ 2 * du * df = 1 + (a + b + a * b - ε ^ 2 * du * df) := by
      dsimp only [u₀, f₀]; ring
    set p : ℝ := a + b + a * b - ε ^ 2 * du * df
    set q : ℝ := a * df - b * du
    set X : ℝ := 2 * b + b ^ 2 - ε ^ 2 * df ^ 2
    have hfp_eq : f_neg * f_pos = 1 + X := by
      dsimp only [f_neg, f_pos, f₀, X]; ring
    have hfp2_eq : (f_neg * f_pos) ^ 2 - 1 = 2 * X + X ^ 2 := by
      rw [hfp_eq]; ring
    have hN_split : N = ((df - du) * p + q * (1 + p)) - (df - du) * (2 * X + X ^ 2) := by
      dsimp only [N]
      rw [hA_eq, hB_eq, show (f_neg * f_pos) ^ 2 = 1 + (2 * X + X ^ 2) by linarith [hfp2_eq]]
      ring
    have hdf_du : |df - du| ≤ 2 := by
      have := abs_sub df du; linarith
    have hdu_df : |du * df| ≤ 1 := by
      rw [abs_mul]
      calc |du| * |df| ≤ 1 * 1 := mul_le_mul hdu hdf (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hdf2 : df ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg df]
    have hε2 : ε ^ 2 ≤ (1 / 8 : ℝ) * η := by nlinarith
    have hp_le : |p| ≤ (9 / 4 : ℝ) * η := by
      dsimp only [p]
      have h1 := abs_sub (a + b + a * b) (ε ^ 2 * du * df)
      have h2 : |a + b + a * b| = a + b + a * b := abs_of_nonneg (by positivity)
      have h3 : |ε ^ 2 * du * df| ≤ ε ^ 2 := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (sq_nonneg ε)]
        exact mul_le_of_le_one_right (sq_nonneg ε) hdu_df
      have hab : a * b ≤ (1 / 8 : ℝ) * η := by nlinarith
      linarith
    have hq_le : |q| ≤ 2 * η := by
      dsimp only [q]
      have h1 := abs_sub (a * df) (b * du)
      rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0] at h1
      have h2 : a * |df| ≤ a := mul_le_of_le_one_right ha0 hdf
      have h3 : b * |du| ≤ b := mul_le_of_le_one_right hb0 hdu
      linarith
    have hX_le : |X| ≤ (9 / 4 : ℝ) * η := by
      dsimp only [X]
      have h1 := abs_sub (2 * b + b ^ 2) (ε ^ 2 * df ^ 2)
      have h2 : |2 * b + b ^ 2| = 2 * b + b ^ 2 := abs_of_nonneg (by positivity)
      have h3 : |ε ^ 2 * df ^ 2| ≤ ε ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (sq_nonneg df)]
        exact mul_le_of_le_one_right (sq_nonneg ε) hdf2
      have hb2 : b ^ 2 ≤ (1 / 8 : ℝ) * η := by nlinarith
      linarith
    have h1p_le : |1 + p| ≤ 3 / 2 := by
      have h1 := abs_add_le (1 : ℝ) p
      rw [abs_one] at h1
      linarith only [h1, hp_le, hη]
    have hX2_le : |2 * X + X ^ 2| ≤ (27 / 4 : ℝ) * η := by
      have h1 := abs_add_le (2 * X) (X ^ 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow] at h1
      have hX_lt1 : |X| ≤ 1 := by linarith only [hX_le, hη]
      have hsq : |X| ^ 2 ≤ |X| := by
        rw [sq]; exact mul_le_of_le_one_right (abs_nonneg X) hX_lt1
      linarith only [h1, hsq, hX_le]
    rw [hN_split]
    have ht1 : |((df - du) * p + q * (1 + p)) - (df - du) * (2 * X + X ^ 2)| ≤
        |(df - du) * p + q * (1 + p)| + |(df - du) * (2 * X + X ^ 2)| :=
      abs_sub _ _
    have ht2 : |(df - du) * p + q * (1 + p)| ≤ |(df - du) * p| + |q * (1 + p)| :=
      abs_add_le _ _
    have hm1 : |(df - du) * p| ≤ 2 * ((9 / 4 : ℝ) * η) := by
      rw [abs_mul]; exact mul_le_mul hdf_du hp_le (abs_nonneg _) (by norm_num)
    have hm2 : |q * (1 + p)| ≤ (2 * η) * (3 / 2 : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hq_le h1p_le (abs_nonneg _) (by positivity)
    have hm3 : |(df - du) * (2 * X + X ^ 2)| ≤ 2 * ((27 / 4 : ℝ) * η) := by
      rw [abs_mul]; exact mul_le_mul hdf_du hX2_le (abs_nonneg _) (by norm_num)
    linarith only [ht1, ht2, hm1, hm2, hm3]
  have hdiv : 4 * ε * |N| / (f_neg * f_pos) ^ 2 ≤ 4 * ε * (21 * η) / (81 / 256 : ℝ) := by
    apply div_le_div₀ (by positivity) _ (by norm_num) hprod_ge
    exact mul_le_mul_of_nonneg_left hN_le (by positivity)
  have hconst : 4 * ε * (21 * η) / (81 / 256 : ℝ) ≤ 268 * ε * η := by
    have hpos : 0 < ε * η := mul_pos hε0 hη0
    have hnum : 4 * (21 : ℝ) / (81 / 256 : ℝ) ≤ 268 := by norm_num
    calc 4 * ε * (21 * η) / (81 / 256 : ℝ)
        = (4 * 21 / (81 / 256 : ℝ)) * (ε * η) := by ring
      _ ≤ 268 * (ε * η) := mul_le_mul_of_nonneg_right hnum (le_of_lt hpos)
      _ = 268 * ε * η := by ring
  exact le_trans hdiv hconst

private lemma t10_coalU_exp_base (η s : ℝ) :
    coalU (fun v => 1 + η * Real.exp (-(2 * v))) s = 1 + (η / 3) * Real.exp (-(2 * s)) := by
  unfold coalU
  have hsplit : (fun v => Real.exp (s - v) * (1 + η * Real.exp (-(2 * v)))) =
      fun v => Real.exp s * Real.exp ((-1 : ℝ) * v) +
        (η * Real.exp s) * Real.exp ((-3 : ℝ) * v) := by
    funext v
    have h1 : Real.exp (s - v) = Real.exp s * Real.exp ((-1 : ℝ) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp ((-1 : ℝ) * v) * Real.exp (-(2 * v)) = Real.exp ((-3 : ℝ) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (s - v) * (1 + η * Real.exp (-(2 * v)))
        = Real.exp s * Real.exp ((-1 : ℝ) * v) +
          (η * Real.exp s) * (Real.exp ((-1 : ℝ) * v) * Real.exp (-(2 * v))) := by rw [h1]; ring
      _ = _ := by rw [h2]
  rw [hsplit]
  have hi1 : MeasureTheory.IntegrableOn (fun v => Real.exp s * Real.exp ((-1 : ℝ) * v)) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s).const_mul _
  have hi2 : MeasureTheory.IntegrableOn (fun v => (η * Real.exp s) * Real.exp ((-3 : ℝ) * v)) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) s).const_mul _
  rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s,
    integral_exp_mul_Ioi (by norm_num : (-3 : ℝ) < 0) s]
  have he1 : Real.exp s * Real.exp (-1 * s) = 1 := by
    rw [← Real.exp_add]; simp
  have he2 : Real.exp s * Real.exp (-3 * s) = Real.exp (-(2 * s)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp s * (-Real.exp (-1 * s) / -1) + η * Real.exp s * (-Real.exp (-3 * s) / -3)
      = (Real.exp s * Real.exp (-1 * s)) + (η / 3) * (Real.exp s * Real.exp (-3 * s)) := by ring
    _ = 1 + (η / 3) * Real.exp (-(2 * s)) := by rw [he1, he2]

private lemma t10_coalU_bound_and_continuous {G : ℝ → ℝ} (hG_cont : Continuous G)
    (hG_bd : ∀ s : ℝ, |G s| ≤ 1) :
    Continuous (coalU G) ∧ ∀ s : ℝ, |coalU G s| ≤ 1 := by
  have hint0 : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp ((-1 : ℝ) * v) * G v) (Set.Ioi (0 : ℝ)) := by
    have hdom := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hG_bd v)
  have hcoal_eq : ∀ s : ℝ, coalU G s =
      Real.exp s * ((∫ v in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * v) * G v) -
        ∫ v in (0 : ℝ)..s, Real.exp ((-1 : ℝ) * v) * G v) := by
    intro s
    unfold coalU
    have hfac : (fun v => Real.exp (s - v) * G v) =
        fun v => Real.exp s * (Real.exp ((-1 : ℝ) * v) * G v) := by
      funext v
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfac, MeasureTheory.integral_const_mul]
    congr 1
    by_cases hs : 0 ≤ s
    · have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s := (Set.Ioc_union_Ioi_eq_Ioi hs).symm
      have hadd := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi hs))
      rw [← hunion, ← intervalIntegral.integral_of_le hs] at hadd
      linarith
    · push Not at hs
      have hs' : s ≤ 0 := le_of_lt hs
      have hints : MeasureTheory.IntegrableOn (fun v : ℝ => Real.exp ((-1 : ℝ) * v) * G v) (Set.Ioi s) := by
        have hdom := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s
        refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (hG_bd v)
      have hunion : Set.Ioi s = Set.Ioc s 0 ∪ Set.Ioi (0 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi hs').symm
      have hadd := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hints.mono_set Set.Ioc_subset_Ioi_self) (hints.mono_set (Set.Ioi_subset_Ioi hs'))
      rw [← hunion, ← intervalIntegral.integral_of_le hs', intervalIntegral.integral_symm 0 s] at hadd
      linarith
  have hcont : Continuous (coalU G) := by
    have hfun : coalU G = fun s => Real.exp s * ((∫ v in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * v) * G v) -
        ∫ v in (0 : ℝ)..s, Real.exp ((-1 : ℝ) * v) * G v) := funext hcoal_eq
    rw [hfun]
    have hprim : Continuous (fun s => ∫ v in (0 : ℝ)..s, Real.exp ((-1 : ℝ) * v) * G v) :=
      intervalIntegral.continuous_primitive (fun a b => (by fun_prop : Continuous _).intervalIntegrable a b) 0
    fun_prop
  refine ⟨hcont, fun s => ?_⟩
  unfold coalU
  have hint_s : MeasureTheory.IntegrableOn (fun v => Real.exp (s - v) * G v) (Set.Ioi s) := by
    have hdom : MeasureTheory.IntegrableOn (fun v => Real.exp s * Real.exp ((-1 : ℝ) * v)) (Set.Ioi s) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s).const_mul _
    refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have heq : Real.exp (s - v) = Real.exp s * Real.exp ((-1 : ℝ) * v) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact mul_le_of_le_one_right (by positivity) (hG_bd v)
  have hdom_s : MeasureTheory.IntegrableOn (fun v => Real.exp s * Real.exp ((-1 : ℝ) * v)) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s).const_mul _
  calc |∫ v in Set.Ioi s, Real.exp (s - v) * G v|
      = ‖∫ v in Set.Ioi s, Real.exp (s - v) * G v‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ v in Set.Ioi s, ‖Real.exp (s - v) * G v‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ v in Set.Ioi s, Real.exp s * Real.exp ((-1 : ℝ) * v) := by
        refine MeasureTheory.setIntegral_mono_on hint_s.norm hdom_s measurableSet_Ioi fun v _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have heq : Real.exp (s - v) = Real.exp s * Real.exp ((-1 : ℝ) * v) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]
        exact mul_le_of_le_one_right (by positivity) (hG_bd v)
    _ = 1 := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s]
        have he1 : Real.exp s * Real.exp (-1 * s) = 1 := by rw [← Real.exp_add]; simp
        calc Real.exp s * (-Real.exp (-1 * s) / -1) = Real.exp s * Real.exp (-1 * s) := by ring
          _ = 1 := he1

private lemma t10_laplace_coalU_identity {G : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hG_cont : Continuous G)
    (hG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0)
    (hG_bd : ∀ s : ℝ, |G s| ≤ 1) :
    ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * coalU G s =
      laplaceReal G 1 - laplaceReal G 2 := by
  have hs2_pos : 0 < s₂ := lt_trans hs1 hs12
  let K : ℝ → ℝ → ℝ := fun s v => Real.exp (-(2 * s)) * (Real.exp (s - v) * G v)
  let H : ℝ → ℝ → ℝ := fun s v => if s < v then K s v else 0
  have hcoal_eq_box : (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * coalU G s) =
      ∫ s in Set.Ioc (0 : ℝ) s₂, ∫ v in Set.Ioc (0 : ℝ) s₂, H s v := by
    have hinner_eq : ∀ s ∈ Set.Ioc (0 : ℝ) s₂,
        Real.exp (-(2 * s)) * coalU G s = ∫ v in Set.Ioc (0 : ℝ) s₂, H s v := by
      intro s hs
      unfold coalU
      rw [← MeasureTheory.integral_const_mul]
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      by_cases hsv : s < v
      · by_cases hv2 : v ≤ s₂
        · have hv_ioc : v ∈ Set.Ioc (0 : ℝ) s₂ := ⟨lt_trans hs.1 hsv, hv2⟩
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hsv), Set.indicator_of_mem hv_ioc]
          simp only [H, K, hsv, ↓reduceIte]
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hsv), Set.indicator_of_notMem (fun hm => hv2 hm.2)]
          rw [hG_supp v (fun hm => hv2 hm.2), mul_zero, mul_zero]
      · rw [Set.indicator_of_notMem (fun hm => hsv (Set.mem_Ioi.mp hm))]
        by_cases hv_ioc : v ∈ Set.Ioc (0 : ℝ) s₂
        · rw [Set.indicator_of_mem hv_ioc]
          simp only [H, hsv, ↓reduceIte]
        · rw [Set.indicator_of_notMem hv_ioc]
    have houter_zero : ∀ s : ℝ, s₂ < s → Real.exp (-(2 * s)) * coalU G s = 0 := by
      intro s hs
      unfold coalU
      have h0 : ∫ v in Set.Ioi s, Real.exp (s - v) * G v = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun v hv => by
          rw [hG_supp v (fun hm => by linarith [hm.2, Set.mem_Ioi.mp hv]), mul_zero]
      rw [h0, mul_zero]
    have hU := t10_coalU_bound_and_continuous hG_cont hG_bd
    have hUc : Continuous (coalU G) := hU.1
    have hint_all : MeasureTheory.IntegrableOn (fun s => Real.exp (-(2 * s)) * coalU G s) (Set.Ioi (0 : ℝ)) := by
      have hdom := (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0)
      refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(2 * s) = (-2 : ℝ) * s by ring]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (hU.2 s)
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s₂ ∪ Set.Ioi s₂ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hs2_pos)).symm
    rw [hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi (le_of_lt hs2_pos)))]
    have htail0 : ∫ s in Set.Ioi s₂, Real.exp (-(2 * s)) * coalU G s = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => houter_zero s hs
    rw [htail0, add_zero]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_eq
  rw [hcoal_eq_box]
  have hH_int : MeasureTheory.Integrable (Function.uncurry H)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂))) := by
    have hK_cont : Continuous (Function.uncurry K) := by
      unfold Function.uncurry K; fun_prop
    have hmeas : MeasureTheory.AEStronglyMeasurable (Function.uncurry H)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)).prod
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂))) := by
      have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
      have hfun : Function.uncurry H = Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry K) := by
        ext ⟨s, v⟩
        simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
      rw [hfun]
      exact hK_cont.aestronglyMeasurable.indicator hopen.measurableSet
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((Set.nonempty_Icc.mpr (le_of_lt hs2_pos)).prod (Set.nonempty_Icc.mpr (le_of_lt hs2_pos)))
      hK_cont.norm.continuousOn
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MeasureTheory.Integrable.of_bound hmeas ‖Function.uncurry K p₀‖ ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂))),
        p ∈ Set.Ioc (0 : ℝ) s₂ ×ˢ Set.Ioc (0 : ℝ) s₂ := by
      rw [MeasureTheory.Measure.prod_restrict]
      exact MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    have hp_icc : p ∈ Set.Icc (0 : ℝ) s₂ ×ˢ Set.Icc (0 : ℝ) s₂ :=
      ⟨⟨le_of_lt hp.1.1, hp.1.2⟩, ⟨le_of_lt hp.2.1, hp.2.2⟩⟩
    dsimp only [Function.uncurry, H]
    split_ifs
    · exact hp₀ hp_icc
    · rw [norm_zero]; exact norm_nonneg _
  rw [MeasureTheory.integral_integral_swap hH_int]
  have hinner_v : ∀ v ∈ Set.Ioc (0 : ℝ) s₂,
      (∫ s in Set.Ioc (0 : ℝ) s₂, H s v) =
        Real.exp (-(1 * v)) * G v - Real.exp (-(2 * v)) * G v := by
    intro v hv
    have hrew : (∫ s in Set.Ioc (0 : ℝ) s₂, H s v) = ∫ s in (0 : ℝ)..v, K s v := by
      rw [intervalIntegral.integral_of_le (le_of_lt hv.1),
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ ∂MeasureTheory.volume, s ≠ v := by
        rw [MeasureTheory.ae_iff]; simp only [not_not]; exact MeasureTheory.measure_singleton v
      filter_upwards [hne] with s hs
      by_cases hmem : s ∈ Set.Ioc (0 : ℝ) v
      · have hsv : s < v := lt_of_le_of_ne hmem.2 hs
        have hmem2 : s ∈ Set.Ioc (0 : ℝ) s₂ := ⟨hmem.1, le_trans hmem.2 hv.2⟩
        rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem]
        simp only [H, hsv, ↓reduceIte]
      · rw [Set.indicator_of_notMem hmem]
        by_cases hmem2 : s ∈ Set.Ioc (0 : ℝ) s₂
        · rw [Set.indicator_of_mem hmem2]
          have hnotlt : ¬ s < v := fun hlt => hmem ⟨hmem2.1, le_of_lt hlt⟩
          simp only [H, hnotlt, ↓reduceIte]
        · rw [Set.indicator_of_notMem hmem2]
    rw [hrew]
    have hfac : (fun s => K s v) = fun s => (Real.exp (-v) * G v) * Real.exp (-s) := by
      funext s; dsimp only [K]
      have he : Real.exp (-(2 * s)) * Real.exp (s - v) = Real.exp (-v) * Real.exp (-s) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-(2 * s)) * (Real.exp (s - v) * G v)
          = (Real.exp (-(2 * s)) * Real.exp (s - v)) * G v := by ring
        _ = (Real.exp (-v) * Real.exp (-s)) * G v := by rw [he]
        _ = (Real.exp (-v) * G v) * Real.exp (-s) := by ring
    rw [hfac, intervalIntegral.integral_const_mul]
    have hint_e : ∫ s in (0 : ℝ)..v, Real.exp (-s) = 1 - Real.exp (-v) := by
      have hd : ∀ s : ℝ, HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-s)) s := fun s => by
        have h := (hasDerivAt_id' s).fun_neg.exp.fun_neg
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((by fun_prop : Continuous _).intervalIntegrable 0 v)]
      simp; ring
    rw [hint_e]
    have he1 : Real.exp (-v) = Real.exp (-(1 * v)) := by congr 1; ring
    have he2 : Real.exp (-v) * Real.exp (-v) = Real.exp (-(2 * v)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-v) * G v * (1 - Real.exp (-v))
        = Real.exp (-v) * G v - (Real.exp (-v) * Real.exp (-v)) * G v := by ring
      _ = Real.exp (-(1 * v)) * G v - Real.exp (-(2 * v)) * G v := by rw [he2, he1]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_v]
  have hi1 : MeasureTheory.IntegrableOn (fun v => Real.exp (-(1 * v)) * G v) (Set.Ioc (0 : ℝ) s₂) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hi2 : MeasureTheory.IntegrableOn (fun v => Real.exp (-(2 * v)) * G v) (Set.Ioc (0 : ℝ) s₂) :=
    ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  rw [MeasureTheory.integral_sub hi1 hi2]
  have hIoc_to_Ioi : ∀ z : ℝ,
      ∫ v in Set.Ioc (0 : ℝ) s₂, Real.exp (-(z * v)) * G v = laplaceReal G z := by
    intro z
    unfold laplaceReal
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hm : v ∈ Set.Icc s₁ s₂
    · have h1 : v ∈ Set.Ioc (0 : ℝ) s₂ := ⟨lt_of_lt_of_le hs1 hm.1, hm.2⟩
      have h2 : v ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hs1 hm.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have hf0 : Real.exp (-(z * v)) * G v = 0 := by rw [hG_supp v hm, mul_zero]
      by_cases h1 : v ∈ Set.Ioc (0 : ℝ) s₂
      · rw [Set.indicator_of_mem h1, hf0]
        by_cases h2 : v ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h2, hf0]
        · rw [Set.indicator_of_notMem h2]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : v ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h2, hf0]
        · rw [Set.indicator_of_notMem h2]
  rw [hIoc_to_Ioi 1, hIoc_to_Ioi 2]

private lemma t10_quantitative_separation
    (G : ℝ → ℝ) (s₁ s₂ η ε : ℝ)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂)
    (hG_cont : Continuous G)
    (hG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0)
    (hG_bd : ∀ s : ℝ, |G s| ≤ 1)
    (hG_lap1 : laplaceReal G 1 = 0)
    (_hG_lap2 : 0 < laplaceReal G 2)
    (hη0 : 0 < η) (hη_gam : η ≤ laplaceReal G 2 / 80) (hη_8 : η ≤ 1 / 8)
    (hε0 : 0 < ε) (hε_η : ε ≤ η) :
    argDelaySlopeFunc (fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s) -
      argDelaySlopeFunc (fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s) ≥
        12 * ε * laplaceReal G 2 := by
  let F₀ : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s))
  let Fpos : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s
  let Fneg : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s
  have hU_G := t10_coalU_bound_and_continuous hG_cont hG_bd
  have hcoal_lin : ∀ (σ s : ℝ), 0 ≤ s → coalU (fun v => F₀ v + σ * G v) s =
      1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s := by
    intro σ s hs
    have h1 : MeasureTheory.IntegrableOn (fun v => Real.exp (s - v) * F₀ v) (Set.Ioi s) := by
      have hdom := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s).const_mul ((1 + η) * Real.exp s)
      refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v hv
      have hv0 : 0 ≤ v := le_trans hs (le_of_lt hv)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq : Real.exp (s - v) = Real.exp s * Real.exp ((-1 : ℝ) * v) := by
        rw [← Real.exp_add]; congr 1; ring
      have hF0_le : |F₀ v| ≤ 1 + η := by
        dsimp only [F₀]; rw [abs_of_pos (by positivity)]
        have : Real.exp (-(2 * v)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      rw [heq]
      calc Real.exp s * Real.exp ((-1 : ℝ) * v) * |F₀ v|
          ≤ Real.exp s * Real.exp ((-1 : ℝ) * v) * (1 + η) :=
            mul_le_mul_of_nonneg_left hF0_le (by positivity)
        _ = (1 + η) * Real.exp s * Real.exp ((-1 : ℝ) * v) := by ring
    have h2 : MeasureTheory.IntegrableOn (fun v => Real.exp (s - v) * G v) (Set.Ioi s) := by
      have hdom := (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) s).const_mul (Real.exp s)
      refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with v _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have heq : Real.exp (s - v) = Real.exp s * Real.exp ((-1 : ℝ) * v) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact mul_le_of_le_one_right (by positivity) (hG_bd v)
    have hrew : (fun v => Real.exp (s - v) * (F₀ v + σ * G v)) =
        fun v => Real.exp (s - v) * F₀ v + σ * (Real.exp (s - v) * G v) := by
      funext v; ring
    have hbase := t10_coalU_exp_base η s
    unfold coalU at hbase ⊢
    rw [hrew, MeasureTheory.integral_add h1 (h2.const_mul σ), MeasureTheory.integral_const_mul]
    dsimp only [F₀]
    rw [hbase]
  have hF_bounds : ∀ (s : ℝ), 0 ≤ s →
      (3 / 4 : ℝ) ≤ Fpos s ∧ Fpos s ≤ 5 / 4 ∧ (3 / 4 : ℝ) ≤ Fneg s ∧ Fneg s ≤ 5 / 4 ∧
      (3 / 4 : ℝ) ≤ coalU Fpos s ∧ coalU Fpos s ≤ 5 / 4 ∧
      (3 / 4 : ℝ) ≤ coalU Fneg s ∧ coalU Fneg s ≤ 5 / 4 := by
    intro s hs
    have hexp_pos : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
    have hexp_le : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hG_s := abs_le.mp (hG_bd s)
    have hUG_s := abs_le.mp (hU_G.2 s)
    have hUp : coalU Fpos s = 1 + (η / 3) * Real.exp (-(2 * s)) + ε * coalU G s :=
      hcoal_lin ε s hs
    have hUn : coalU Fneg s = 1 + (η / 3) * Real.exp (-(2 * s)) + (-ε) * coalU G s := by
      have hfn : Fneg = fun v => F₀ v + (-ε) * G v := by funext v; dsimp only [Fneg, F₀]; ring
      rw [hfn]; exact hcoal_lin (-ε) s hs
    dsimp only [Fpos, Fneg]
    rw [hUp, hUn]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hF_integrable : ∀ (σ : ℝ), |σ| ≤ ε →
      MeasureTheory.IntegrableOn
        (fun s => Real.exp (-(2 * s)) * (coalU (fun v => F₀ v + σ * G v) s / (F₀ s + σ * G s)) ^ 2)
        (Set.Ioi (0 : ℝ)) := by
    intro σ hσ
    have hcont_on : ContinuousOn
        (fun s => Real.exp (-(2 * s)) * (coalU (fun v => F₀ v + σ * G v) s / (F₀ s + σ * G s)) ^ 2)
        (Set.Ioi (0 : ℝ)) := by
      have hcont_rhs : ContinuousOn
          (fun s => Real.exp (-(2 * s)) *
            ((1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s) / (F₀ s + σ * G s)) ^ 2)
          (Set.Ioi (0 : ℝ)) := by
        refine (by fun_prop : Continuous _).continuousOn.mul ?_
        refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.div (by have := hU_G.1; fun_prop) (by fun_prop) ?_
        intro s hs
        have hs0 : 0 ≤ s := le_of_lt hs
        have h1 : |σ * G s| ≤ 1 / 8 := by
          rw [abs_mul]; exact le_trans (mul_le_mul hσ (hG_bd s) (abs_nonneg _) (le_of_lt hε0)) (by linarith)
        have h2 := (abs_le.mp h1).1
        have h3 : 0 < η * Real.exp (-(2 * s)) := by positivity
        dsimp only [F₀]; linarith
      exact hcont_rhs.congr fun s hs => by rw [hcoal_lin σ s (le_of_lt hs)]
    have hdom0 : MeasureTheory.IntegrableOn (fun s : ℝ => (4 : ℝ) * Real.exp ((-2 : ℝ) * s)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (4 : ℝ)
    have hdom : MeasureTheory.IntegrableOn (fun s : ℝ => (4 : ℝ) * Real.exp (-(2 * s))) (Set.Ioi (0 : ℝ)) :=
      hdom0.congr_fun (fun s _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
    refine hdom.mono' (hcont_on.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _),
      hcoal_lin σ s hs0]
    have hσG : |σ * G s| ≤ 1 / 8 := by
      rw [abs_mul]; exact le_trans (mul_le_mul hσ (hG_bd s) (abs_nonneg _) (le_of_lt hε0)) (by linarith)
    have hσU : |σ * coalU G s| ≤ 1 / 8 := by
      rw [abs_mul]; exact le_trans (mul_le_mul hσ (hU_G.2 s) (abs_nonneg _) (le_of_lt hε0)) (by linarith)
    have hexp_pos : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
    have hexp_le : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_ge : 3 / 4 ≤ F₀ s + σ * G s := by dsimp only [F₀]; nlinarith [(abs_le.mp hσG).1]
    have hnum_le : |1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s| ≤ 5 / 4 := by
      rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hσU).1, (abs_le.mp hσU).2]
    have hratio : ((1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s) / (F₀ s + σ * G s)) ^ 2 ≤ 4 := by
      have habs : |(1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s) / (F₀ s + σ * G s)| ≤ 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < F₀ s + σ * G s)]
        rw [div_le_iff₀ (by linarith)]; linarith
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at this; linarith
    calc Real.exp (-(2 * s)) * ((1 + (η / 3) * Real.exp (-(2 * s)) + σ * coalU G s) / (F₀ s + σ * G s)) ^ 2
        ≤ Real.exp (-(2 * s)) * 4 := mul_le_mul_of_nonneg_left hratio (Real.exp_nonneg _)
      _ = 4 * Real.exp (-(2 * s)) := mul_comm _ _
  have hI_neg_int : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(2 * s)) * (coalU Fneg s / Fneg s) ^ 2) (Set.Ioi (0 : ℝ)) := by
    have hfn : Fneg = fun v => F₀ v + (-ε) * G v := by funext v; dsimp only [Fneg, F₀]; ring
    rw [hfn]
    exact hF_integrable (-ε) (by rw [abs_neg, abs_of_pos hε0])
  have hI_pos_int : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(2 * s)) * (coalU Fpos s / Fpos s) ^ 2) (Set.Ioi (0 : ℝ)) :=
    hF_integrable ε (by rw [abs_of_pos hε0])
  have hI_G_int : MeasureTheory.IntegrableOn (fun s => Real.exp (-(2 * s)) * G s) (Set.Ioi (0 : ℝ)) := by
    have hdom := integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
    refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(2 * s) = (-2 : ℝ) * s by ring]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hG_bd s)
  have hI_UG_int : MeasureTheory.IntegrableOn (fun s => Real.exp (-(2 * s)) * coalU G s) (Set.Ioi (0 : ℝ)) := by
    have hdom := integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
    have := hU_G.1
    refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(2 * s) = (-2 : ℝ) * s by ring]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (hU_G.2 s)
  have hmain_int : MeasureTheory.IntegrableOn
      (fun s => Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s))) (Set.Ioi (0 : ℝ)) := by
    have hrew : (fun s => Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s))) =
        fun s => (4 * ε) * (Real.exp (-(2 * s)) * G s - Real.exp (-(2 * s)) * coalU G s) := by
      funext s; ring
    rw [hrew]
    exact (hI_G_int.sub hI_UG_int).const_mul (4 * ε)
  have hmain_val : 2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s)) =
      16 * ε * laplaceReal G 2 := by
    have hrew : (fun s => Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s))) =
        fun s => (4 * ε) * (Real.exp (-(2 * s)) * G s - Real.exp (-(2 * s)) * coalU G s) := by
      funext s; ring
    rw [hrew, MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hI_G_int hI_UG_int,
      t10_laplace_coalU_identity hs1 hs12 hG_cont hG_supp hG_bd, hG_lap1]
    change 2 * (4 * ε * (laplaceReal G 2 - (0 - laplaceReal G 2))) = 16 * ε * laplaceReal G 2
    ring
  let R : ℝ → ℝ := fun s =>
    Real.exp (-(2 * s)) *
      ((coalU Fneg s / Fneg s) ^ 2 - (coalU Fpos s / Fpos s) ^ 2 - 4 * ε * (G s - coalU G s))
  have hR_int : MeasureTheory.IntegrableOn R (Set.Ioi (0 : ℝ)) := by
    have hrew : R = fun s =>
        (Real.exp (-(2 * s)) * (coalU Fneg s / Fneg s) ^ 2 -
          Real.exp (-(2 * s)) * (coalU Fpos s / Fpos s) ^ 2) -
          Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s)) := by
      funext s; dsimp only [R]; ring
    rw [hrew]
    exact (hI_neg_int.sub hI_pos_int).sub hmain_int
  have hdiff_split : argDelaySlopeFunc Fneg - argDelaySlopeFunc Fpos =
      16 * ε * laplaceReal G 2 + 2 * ∫ s in Set.Ioi (0 : ℝ), R s := by
    have hrew : R = fun s =>
        (Real.exp (-(2 * s)) * (coalU Fneg s / Fneg s) ^ 2 -
          Real.exp (-(2 * s)) * (coalU Fpos s / Fpos s) ^ 2) -
          Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s)) := by
      funext s; dsimp only [R]; ring
    have hsub1 : MeasureTheory.IntegrableOn
        (fun s => Real.exp (-(2 * s)) * (coalU Fneg s / Fneg s) ^ 2 -
          Real.exp (-(2 * s)) * (coalU Fpos s / Fpos s) ^ 2) (Set.Ioi (0 : ℝ)) :=
      hI_neg_int.sub hI_pos_int
    have hR_eval : ∫ s in Set.Ioi (0 : ℝ), R s =
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * (coalU Fneg s / Fneg s) ^ 2) -
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * (coalU Fpos s / Fpos s) ^ 2) -
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * (4 * ε * (G s - coalU G s))) := by
      rw [hrew, MeasureTheory.integral_sub hsub1 hmain_int, MeasureTheory.integral_sub hI_neg_int hI_pos_int]
    unfold argDelaySlopeFunc
    linarith [hR_eval, hmain_val]
  have hR_bound : |2 * ∫ s in Set.Ioi (0 : ℝ), R s| ≤ 268 * ε * η := by
    have hdom0 : MeasureTheory.IntegrableOn (fun s : ℝ => (268 * ε * η) * Real.exp ((-2 : ℝ) * s)) (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (268 * ε * η)
    have hdom : MeasureTheory.IntegrableOn (fun s => (268 * ε * η) * Real.exp (-(2 * s))) (Set.Ioi (0 : ℝ)) :=
      hdom0.congr_fun (fun s _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hnorm_le : |∫ s in Set.Ioi (0 : ℝ), R s| ≤ ∫ s in Set.Ioi (0 : ℝ), (268 * ε * η) * Real.exp (-(2 * s)) := by
      calc |∫ s in Set.Ioi (0 : ℝ), R s|
          = ‖∫ s in Set.Ioi (0 : ℝ), R s‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖R s‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ s in Set.Ioi (0 : ℝ), (268 * ε * η) * Real.exp (-(2 * s)) := by
            refine MeasureTheory.setIntegral_mono_on hR_int.norm hdom measurableSet_Ioi fun s hs => ?_
            have hs0 : 0 ≤ s := le_of_lt hs
            rw [Real.norm_eq_abs]
            dsimp only [R]
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hpt := t10_pointwise_separation_error
              (a := (η / 3) * Real.exp (-(2 * s)))
              (b := η * Real.exp (-(2 * s)))
              (du := coalU G s) (df := G s)
              (by positivity)
              (by have : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith)
              (by positivity)
              (by have : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); nlinarith)
              (hU_G.2 s) (hG_bd s) hη0 hη_8 hε0 hε_η
            have hUp : coalU Fpos s = 1 + (η / 3) * Real.exp (-(2 * s)) + ε * coalU G s :=
              hcoal_lin ε s hs0
            have hUn : coalU Fneg s = 1 + (η / 3) * Real.exp (-(2 * s)) - ε * coalU G s := by
              have hfn : Fneg = fun v => F₀ v + (-ε) * G v := by funext v; dsimp only [Fneg, F₀]; ring
              rw [hfn, hcoal_lin (-ε) s hs0]; ring
            dsimp only at hpt
            rw [← hUn, ← hUp] at hpt
            have hmul := mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg (-(2 * s)))
            dsimp only [Fpos, Fneg]
            linarith
    have hdom_val : ∫ s in Set.Ioi (0 : ℝ), (268 * ε * η) * Real.exp (-(2 * s)) = (268 * ε * η) * (1 / 2) := by
      rw [MeasureTheory.integral_const_mul]
      have hrew : (fun s : ℝ => Real.exp (-(2 * s))) = fun s : ℝ => Real.exp ((-2 : ℝ) * s) := by
        funext s; rw [neg_mul]
      rw [hrew, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
      norm_num
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hη_bd : 268 * ε * η ≤ 4 * ε * laplaceReal G 2 := by
    have h1 : 80 * η ≤ laplaceReal G 2 := by linarith
    have h2 : 320 * ε * η ≤ 4 * ε * laplaceReal G 2 := by nlinarith
    have h3 : 268 * ε * η ≤ 320 * ε * η := by nlinarith
    linarith
  have habs_lo := (abs_le.mp hR_bound).1
  change argDelaySlopeFunc Fneg - argDelaySlopeFunc Fpos ≥ 12 * ε * laplaceReal G 2
  linarith

/-- Target 10 (§6 step 3, Theorem 1.5 end-to-end): Explicit derivative bounds on `[3/4, 5/4]²`,
quantitative `J(F_-) - J(F_+) ≥ 12 ε γ` lower bound on the leading `r⁻²` exact-ARG
delay-slope functional, and end-to-end existence of smooth strictly monotone bounded positive
histories sharing all single-locus first and second moments across every `n ≥ 2` while
strictly separated by `≥ 12 ε γ > 0` on the single same-pair exact-ARG curve `V₂(r)`. -/
theorem t10_single_locus_arg_quantitative_separation :
    (∀ u f : ℝ, 3 / 4 ≤ u → u ≤ 5 / 4 → 3 / 4 ≤ f → f ≤ 5 / 4 →
      |1 / f ^ 2| + |-(2 * u / f ^ 3)| ≤ 16 / 9 + 160 / 27 ∧
      (16 / 9 + 160 / 27 : ℝ) < 8 ∧
      |2 * u / f ^ 3| + |-(3 * u ^ 2 / f ^ 4)| ≤ 160 / 27 + 400 / 27 ∧
      (160 / 27 + 400 / 27 : ℝ) < 21) ∧
    (∀ (G : ℝ → ℝ) (s₁ s₂ η ε : ℝ),
      0 < s₁ → s₁ < s₂ →
      Continuous G →
      (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) →
      (∀ s : ℝ, |G s| ≤ 1) →
      laplaceReal G 1 = 0 →
      0 < laplaceReal G 2 →
      0 < η → η ≤ laplaceReal G 2 / 80 → η ≤ 1 / 8 →
      0 < ε → ε ≤ η →
      argDelaySlopeFunc (fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s) -
        argDelaySlopeFunc (fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s) ≥
          12 * ε * laplaceReal G 2) ∧
    (∃ (Fpos Fneg : ℝ → ℝ) (s₁ s₂ ε γ : ℝ),
      0 < s₁ ∧ s₁ < s₂ ∧ 0 < ε ∧ 0 < γ ∧
      ContDiff ℝ (⊤ : ℕ∞) Fpos ∧ ContDiff ℝ (⊤ : ℕ∞) Fneg ∧
      StrictAntiOn Fpos (Set.Ici 0) ∧ StrictAntiOn Fneg (Set.Ici 0) ∧
      (∃ lo hi : ℝ, IsBoundedPos Fpos lo hi ∧ IsBoundedPos Fneg lo hi) ∧
      (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → Fpos s = Fneg s) ∧
      (∀ s : ℝ, s ∉ Set.Ioo s₁ s₂ →
        ∫ u in (0 : ℝ)..s, Fpos u = ∫ u in (0 : ℝ)..s, Fneg u) ∧
      (∀ j : ℕ, 2 ≤ j → laplaceReal Fpos (coalRate j) = laplaceReal Fneg (coalRate j)) ∧
      (∀ i j : ℕ, 2 ≤ j → j ≤ i →
        singleLocusBilinear i j Fpos = singleLocusBilinear i j Fneg) ∧
      argDelaySlopeFunc Fneg - argDelaySlopeFunc Fpos ≥ 12 * ε * γ) := by
  refine ⟨t10_box_derivative_bounds, t10_quantitative_separation, ?_⟩
  obtain ⟨G₀, s₁, s₂, hs1, hs12, hG₀_sm, hG₀_supp, hG₀_lap0, hG₀_lap2, hG₀_Z⟩ :=
    t09_single_locus_all_n_moment_invariance.2.1
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_of_lt hs12)) hG₀_sm.continuous.abs.continuousOn
  set M : ℝ := |G₀ u₀| + 1
  have hM_pos : 0 < M := by positivity
  let G : ℝ → ℝ := fun s => G₀ s / M
  have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G := hG₀_sm.div_const M
  have hG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0 := fun s hs => by
    dsimp only [G]; rw [hG₀_supp s hs, zero_div]
  have hG_bd : ∀ s : ℝ, |G s| ≤ 1 := fun s => by
    dsimp only [G]
    rw [abs_div, abs_of_pos hM_pos, div_le_one hM_pos]
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · have hmax : |G₀ s| ≤ |G₀ u₀| := hu₀ hs
      dsimp only [M]; linarith
    · rw [hG₀_supp s hs, abs_zero]; linarith
  have hG_lap_eq : ∀ z : ℝ, laplaceReal G z = laplaceReal G₀ z / M := by
    intro z
    unfold laplaceReal
    have hrew : (fun x => Real.exp (-(z * x)) * G x) = fun x => (Real.exp (-(z * x)) * G₀ x) / M := by
      funext x; dsimp only [G]; ring
    rw [hrew, MeasureTheory.integral_div]
  have hG_lap0 : laplaceReal G 0 = 0 := by rw [hG_lap_eq, hG₀_lap0, zero_div]
  have hG_lap2 : 0 < laplaceReal G 2 := by rw [hG_lap_eq]; exact div_pos hG₀_lap2 hM_pos
  have hG_Z : ∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z := by
    intro z hz
    have h0 := hG₀_Z z hz
    refine ⟨by rw [hG_lap_eq, h0.1, zero_div], ?_⟩
    have hfun : laplaceReal G = fun w => laplaceReal G₀ w / M := funext hG_lap_eq
    rw [hfun]
    simpa using h0.2.div_const M
  have hG_lap1 : laplaceReal G 1 = 0 := by
    have h1 : (1 : ℝ) ∈ Zset := ⟨2, le_rfl, Or.inl (by unfold coalRate; norm_num)⟩
    exact (hG_Z 1 h1).1
  set γ : ℝ := laplaceReal G 2
  set η : ℝ := min (γ / 80) (1 / 8)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨ε₀, hε₀_pos, hT09⟩ :=
    t09_single_locus_all_n_moment_invariance.2.2 G s₁ s₂ η hs1 hs12 hη_pos hG_sm hG_supp hG_lap0 hG_Z
  set ε : ℝ := min (ε₀ / 2) η
  have hε_pos : 0 < ε := lt_min (by positivity) hη_pos
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le : ε ≤ η := min_le_right _ _
  have hmom := hT09 ε hε_pos hε_lt
  have hsep := t10_quantitative_separation G s₁ s₂ η ε hs1 hs12 hG_sm.continuous hG_supp hG_bd
    hG_lap1 hG_lap2 hη_pos (min_le_left _ _) (min_le_right _ _) hε_pos hε_le
  exact ⟨fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s,
    fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s,
    s₁, s₂, ε, γ, hs1, hs12, hε_pos, hG_lap2,
    hmom.1, hmom.2.1, hmom.2.2.1, hmom.2.2.2.1, hmom.2.2.2.2.1,
    hmom.2.2.2.2.2.1, hmom.2.2.2.2.2.2.1, hmom.2.2.2.2.2.2.2.1, hmom.2.2.2.2.2.2.2.2, hsep⟩

end TwoLocusContrasts

