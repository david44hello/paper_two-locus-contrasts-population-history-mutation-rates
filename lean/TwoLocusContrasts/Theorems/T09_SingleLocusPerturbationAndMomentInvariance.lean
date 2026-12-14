-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

/-! ### Part 1: Gap `2 ∉ Zset` and Sequence Enumeration -/

private lemma t09_coalRate_ge_one {j : ℕ} (hj : 2 ≤ j) : 1 ≤ coalRate j := by
  unfold coalRate
  have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  nlinarith

private lemma t09_gap_two (j : ℕ) (hj : 2 ≤ j) : coalRate j ≠ 2 ∧ coalRate j + 2 ≠ 2 := by
  unfold coalRate
  by_cases h2 : j = 2
  · subst h2; norm_num
  · by_cases h3 : j = 3
    · subst h3; norm_num
    · have hj4 : 4 ≤ j := by omega
      have hj4' : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
      have hge : 6 ≤ (j : ℝ) * ((j : ℝ) - 1) / 2 := by nlinarith
      constructor <;> linarith

private noncomputable def t09_alpha (n : ℕ) : ℝ :=
  if n % 2 = 0 then coalRate (n / 2 + 2) else coalRate (n / 2 + 2) + 2

private lemma t09_alpha_ge_one (n : ℕ) : 1 ≤ t09_alpha n := by
  unfold t09_alpha
  have h1 : 1 ≤ coalRate (n / 2 + 2) := t09_coalRate_ge_one (by omega)
  split_ifs <;> linarith

private lemma t09_alpha_ne_two (n : ℕ) : t09_alpha n ≠ 2 := by
  unfold t09_alpha
  have h := t09_gap_two (n / 2 + 2) (by omega)
  split_ifs
  · exact h.1
  · exact h.2

private lemma t09_alpha_quad_lower (n : ℕ) : ((n : ℝ) + 1) ^ 2 / 8 ≤ t09_alpha n := by
  have hcr : ((n : ℝ) + 1) ^ 2 / 8 ≤ coalRate (n / 2 + 2) := by
    unfold coalRate
    set k : ℕ := n / 2
    have hmod : n = 2 * k ∨ n = 2 * k + 1 := by omega
    rcases hmod with hn | hn
    · rw [hn]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · rw [hn]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold t09_alpha
  split_ifs <;> linarith

private lemma t09_mem_Zset_exists {z : ℝ} (hz : z ∈ Zset) : ∃ n : ℕ, t09_alpha n = z := by
  rcases hz with ⟨j, hj, rfl | rfl⟩
  · refine ⟨2 * (j - 2), ?_⟩
    unfold t09_alpha
    have hm : (2 * (j - 2)) % 2 = 0 := by omega
    have hd : (2 * (j - 2)) / 2 + 2 = j := by omega
    simp only [hm, ↓reduceIte, hd]
  · refine ⟨2 * (j - 2) + 1, ?_⟩
    unfold t09_alpha
    have hm : (2 * (j - 2) + 1) % 2 ≠ 0 := by omega
    have hd : (2 * (j - 2) + 1) / 2 + 2 = j := by omega
    simp only [hm, ↓reduceIte, hd]

/-! ### Part 2: Compactly Supported Smooth Perturbation via Infinite Shift-Product -/

private noncomputable def t09_w (n : ℕ) : ℝ := (((n : ℝ) + 2) ^ 2)⁻¹

private noncomputable def t09_d (n : ℕ) : ℝ := 2 * Real.log ((n : ℝ) + 2) / t09_alpha n

private lemma t09_w_pos (n : ℕ) : 0 < t09_w n := by
  unfold t09_w; positivity

private lemma t09_w_le_quarter (n : ℕ) : t09_w n ≤ 1 / 4 := by
  unfold t09_w
  rw [one_div, inv_le_inv₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

private lemma t09_d_pos (n : ℕ) : 0 < t09_d n := by
  unfold t09_d
  have hlog : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha : 0 < t09_alpha n := lt_of_lt_of_le zero_lt_one (t09_alpha_ge_one n)
  positivity

private lemma t09_exp_alpha_d (n : ℕ) : Real.exp (-(t09_alpha n * t09_d n)) = t09_w n := by
  have ha : t09_alpha n ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (t09_alpha_ge_one n))
  have hmul : t09_alpha n * t09_d n = 2 * Real.log ((n : ℝ) + 2) := by
    unfold t09_d; field_simp [ha]
  rw [hmul, Real.exp_neg]
  have h2 : Real.exp (2 * Real.log ((n : ℝ) + 2)) = ((n : ℝ) + 2) ^ 2 := by
    rw [show (2 : ℝ) * Real.log ((n : ℝ) + 2) = ((2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity)]
  rw [h2]; rfl

private lemma t09_w_summable : Summable t09_w := by
  have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have h1 := h0.comp_injective (fun a b (hab : a + 2 = b + 2) => by omega)
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, t09_w, Nat.cast_add, Nat.cast_ofNat]

private lemma t09_d_summable : Summable t09_d := by
  have h0 : Summable (fun k : ℕ => ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have h1 : Summable (fun n : ℕ => (64 : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (h0.comp_injective Nat.succ_injective).mul_left 64
  refine Summable.of_nonneg_of_le (fun n => le_of_lt (t09_d_pos n)) (fun n => ?_) h1
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlog : Real.log ((n : ℝ) + 2) ≤ 2 * Real.sqrt ((n : ℝ) + 2) := by
    have hs : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr hn2
    have hsq : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
      have : Real.sqrt ((n : ℝ) + 2) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt (le_of_lt hn2)
      conv_lhs => rw [← this, Real.log_pow]
      ring
    rw [hsq]
    linarith [Real.log_le_sub_one_of_pos hs]
  have hsqrt : Real.sqrt ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hle : (n : ℝ) + 2 ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1' : ((n : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (4 * ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (le_of_lt hn2) hle (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (le_of_lt hn1)] at h1'
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have ha_ge : ((n : ℝ) + 1) ^ 2 / 8 ≤ t09_alpha n := t09_alpha_quad_lower n
  have ha_pos : 0 < t09_alpha n := lt_of_lt_of_le zero_lt_one (t09_alpha_ge_one n)
  unfold t09_d
  have hdiv : 2 * Real.log ((n : ℝ) + 2) / t09_alpha n ≤
      2 * (4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) ^ 2 / 8) := by
    apply div_le_div₀ (by positivity) (by linarith) (by positivity) ha_ge
  refine le_trans hdiv ?_
  have hrpow : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 =
      (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    push_cast
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hn1]
    rw [show (1 / 2 : ℝ) - (2 : ℕ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hn1)]
  exact le_of_eq (by
    calc 2 * (4 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) ^ 2 / 8)
        = 64 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          field_simp [ne_of_gt hn1]; ring
      _ = 64 * (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow])

/-! ### Helper: Support, Laplace Transform, and Shift Operator -/

private lemma t09_setIntegral_Ioi_eq_interval {f : ℝ → ℝ} {s₁ s₂ : ℝ}
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hsupp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → f s = 0) :
    ∫ s in Set.Ioi (0 : ℝ), f s = ∫ s in s₁..s₂, f s := by
  rw [intervalIntegral.integral_of_le (le_of_lt hs12)]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂MeasureTheory.volume, s ≠ s₁ := by
    rw [MeasureTheory.ae_iff]
    simp only [not_not]
    exact MeasureTheory.measure_singleton s₁
  filter_upwards [hne] with s hs
  by_cases hmem : s ∈ Set.Icc s₁ s₂
  · have hioi : s ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hs1 hmem.1
    have hioc : s ∈ Set.Ioc s₁ s₂ := ⟨lt_of_le_of_ne hmem.1 (Ne.symm hs), hmem.2⟩
    rw [Set.indicator_of_mem hioi, Set.indicator_of_mem hioc]
  · have hf0 : f s = 0 := hsupp s hmem
    by_cases h1 : s ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem h1, hf0]
      by_cases h2 : s ∈ Set.Ioc s₁ s₂
      · rw [Set.indicator_of_mem h2, hf0]
      · rw [Set.indicator_of_notMem h2]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : s ∈ Set.Ioc s₁ s₂
      · rw [Set.indicator_of_mem h2, hf0]
      · rw [Set.indicator_of_notMem h2]

private lemma t09_laplaceReal_eq_interval {G : ℝ → ℝ} {s₁ s₂ : ℝ} (z : ℝ)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hsupp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) :
    laplaceReal G z = ∫ s in s₁..s₂, Real.exp (-(z * s)) * G s := by
  unfold laplaceReal
  refine t09_setIntegral_Ioi_eq_interval hs1 hs12 fun s hs => ?_
  rw [hsupp s hs, mul_zero]

private lemma t09_laplaceReal_shift {f : ℝ → ℝ} {s₁ s₂ d : ℝ} (z : ℝ)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hd : 0 ≤ d)
    (hsupp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → f s = 0) :
    laplaceReal (fun s => f (s - d)) z = Real.exp (-(z * d)) * laplaceReal f z := by
  have hsupp_d : ∀ s : ℝ, s ∉ Set.Icc (s₁ + d) (s₂ + d) → f (s - d) = 0 := by
    intro s hs
    apply hsupp (s - d)
    intro hmem
    exact hs ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [t09_laplaceReal_eq_interval z (by linarith) (by linarith) hsupp_d,
    t09_laplaceReal_eq_interval z hs1 hs12 hsupp]
  have hcomp : ∫ s in (s₁ + d)..(s₂ + d), Real.exp (-(z * s)) * f (s - d) =
      ∫ u in s₁..s₂, Real.exp (-(z * (u + d))) * f u := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun u => Real.exp (-(z * (u + d))) * f u) d (a := s₁ + d) (b := s₂ + d)
    simpa [sub_add_cancel, add_sub_cancel_right] using h
  rw [hcomp]
  have hfac : (fun u => Real.exp (-(z * (u + d))) * f u) =
      fun u => Real.exp (-(z * d)) * (Real.exp (-(z * u)) * f u) := by
    funext u
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hfac, intervalIntegral.integral_const_mul]

private lemma t09_exp_sub_lin_bound {u : ℝ} (hu : u ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg hnn]
  let k : ℝ → ℝ := fun x => 2 * x ^ 2 - (Real.exp x - 1 - x)
  let k' : ℝ → ℝ := fun x => 4 * x + 1 - Real.exp x
  have hk_deriv : ∀ x : ℝ, HasDerivAt k (k' x) x := fun x => by
    have h1 : HasDerivAt (fun s => 2 * s ^ 2) (4 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring
    have h2 := ((Real.hasDerivAt_exp x).fun_sub (hasDerivAt_const x (1 : ℝ))).fun_sub (hasDerivAt_id' x)
    convert h1.fun_sub h2 using 1
    dsimp only [k']; ring
  have hk'_deriv : ∀ x : ℝ, HasDerivAt k' (4 - Real.exp x) x := fun x => by
    have h1 := ((hasDerivAt_id' x).const_mul (4 : ℝ)).fun_add (hasDerivAt_const x (1 : ℝ))
    convert h1.fun_sub (Real.hasDerivAt_exp x) using 1; ring
  have hk'_mono : MonotoneOn k' (Set.Iic (1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun x _ => (hk'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hk'_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hk'_deriv x).deriv]
    rw [interior_Iic] at hx
    have hle : Real.exp x ≤ Real.exp (1 : ℝ) := Real.exp_le_exp.mpr (le_of_lt hx)
    have h4 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hk'0 : k' 0 = 0 := by simp [k']
  have hk0 : k 0 = 0 := by simp [k]
  suffices h0le : 0 ≤ k u by dsimp only [k] at h0le; linarith
  by_cases h0 : 0 ≤ u
  · have hmono : MonotoneOn k (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hk_deriv x).deriv]
      rw [interior_Icc] at hx
      have := hk'_mono (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1))
        (Set.mem_Iic.mpr (le_of_lt hx.2)) (le_of_lt hx.1)
      linarith
    rw [← hk0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨h0, hu⟩ h0
  · push Not at h0
    have hanti : AntitoneOn k (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hk_deriv x).deriv]
      rw [interior_Iic] at hx
      have hxlt : x < 0 := Set.mem_Iio.mp hx
      have := hk'_mono (Set.mem_Iic.mpr (by linarith : x ≤ 1))
        (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1)) (le_of_lt hxlt)
      linarith
    rw [← hk0]
    exact hanti (le_of_lt h0) le_rfl (le_of_lt h0)

private lemma t09_laplaceReal_hasDerivAt {G : ℝ → ℝ} {s₁ s₂ : ℝ} (z : ℝ)
    (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hG_cont : Continuous G)
    (hsupp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) :
    HasDerivAt (laplaceReal G) (-(∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * G s)) z := by
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc s₁ s₂, |Real.exp (-(z * s)) * G s| ≤ M := by
    have hcont : Continuous (fun s => |Real.exp (-(z * s)) * G s|) := by fun_prop
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hs12)) hcont.continuousOn
    exact ⟨|Real.exp (-(z * s₀)) * G s₀|, abs_nonneg _, fun s hs => hs₀ hs⟩
  obtain ⟨M, hM_nn, hM⟩ := hM_ex
  have hder_int : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * G s =
      ∫ s in s₁..s₂, s * Real.exp (-(z * s)) * G s := by
    refine t09_setIntegral_Ioi_eq_interval hs1 hs12 fun s hs => ?_
    rw [hsupp s hs, mul_zero]
  rw [hder_int, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro r hr
  have hs2_pos : 0 < s₂ := lt_trans hs1 hs12
  have hs21_pos : 0 < s₂ - s₁ := sub_pos.mpr hs12
  set K : ℝ := 2 * M * s₂ ^ 2 * (s₂ - s₁)
  have hK_nn : 0 ≤ K := by positivity
  set δ : ℝ := min (1 / (s₂ + 1)) (r / (K + 1))
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hr (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  rw [t09_laplaceReal_eq_interval (z + h) hs1 hs12 hsupp,
    t09_laplaceReal_eq_interval z hs1 hs12 hsupp]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have hdiff_eq : (∫ s in s₁..s₂, Real.exp (-((z + h) * s)) * G s) -
      (∫ s in s₁..s₂, Real.exp (-(z * s)) * G s) -
      h * -(∫ s in s₁..s₂, s * Real.exp (-(z * s)) * G s) =
      ∫ s in s₁..s₂, (Real.exp (-(z * s)) * G s) * (Real.exp (-(h * s)) - 1 - (-(h * s))) := by
    have hi1 : IntervalIntegrable (fun s => Real.exp (-((z + h) * s)) * G s) MeasureTheory.volume s₁ s₂ :=
      (by fun_prop : Continuous _).intervalIntegrable s₁ s₂
    have hi2 : IntervalIntegrable (fun s => Real.exp (-(z * s)) * G s) MeasureTheory.volume s₁ s₂ :=
      (by fun_prop : Continuous _).intervalIntegrable s₁ s₂
    have hi3 : IntervalIntegrable (fun s => h * (s * Real.exp (-(z * s)) * G s)) MeasureTheory.volume s₁ s₂ :=
      (by fun_prop : Continuous _).intervalIntegrable s₁ s₂
    have h1 : (∫ s in s₁..s₂, Real.exp (-((z + h) * s)) * G s) -
        (∫ s in s₁..s₂, Real.exp (-(z * s)) * G s) -
        h * -(∫ s in s₁..s₂, s * Real.exp (-(z * s)) * G s) =
        ((∫ s in s₁..s₂, Real.exp (-((z + h) * s)) * G s) -
          (∫ s in s₁..s₂, Real.exp (-(z * s)) * G s)) +
          ∫ s in s₁..s₂, h * (s * Real.exp (-(z * s)) * G s) := by
      rw [intervalIntegral.integral_const_mul]; ring
    rw [h1, ← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_add (hi1.sub hi2) hi3]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hexp : Real.exp (-((z + h) * s)) = Real.exp (-(z * s)) * Real.exp (-(h * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [hdiff_eq]
  have hnorm_le : |∫ s in s₁..s₂, (Real.exp (-(z * s)) * G s) * (Real.exp (-(h * s)) - 1 - (-(h * s)))| ≤
      K * h ^ 2 := by
    have hbd : ∀ s ∈ Set.uIoc s₁ s₂,
        ‖(Real.exp (-(z * s)) * G s) * (Real.exp (-(h * s)) - 1 - (-(h * s)))‖ ≤
          2 * M * s₂ ^ 2 * h ^ 2 := by
      intro s hs
      rw [Set.uIoc_of_le (le_of_lt hs12)] at hs
      have hs_icc : s ∈ Set.Icc s₁ s₂ := ⟨le_of_lt hs.1, hs.2⟩
      have hs_pos : 0 ≤ s := le_trans (le_of_lt hs1) hs_icc.1
      have hhs_le : -(h * s) ≤ 1 := by
        have h1 : |h| ≤ 1 / (s₂ + 1) := le_trans (le_of_lt hh) (min_le_left _ _)
        have h2 : |-(h * s)| = |h| * s := by rw [abs_neg, abs_mul, abs_of_nonneg hs_pos]
        have h3 : |h| * s ≤ (1 / (s₂ + 1)) * s₂ := mul_le_mul h1 hs_icc.2 hs_pos (by positivity)
        have h4 : (1 / (s₂ + 1)) * s₂ ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (by positivity)]; linarith
        linarith [(abs_le.mp (le_trans (le_of_eq h2) (le_trans h3 h4))).2]
      rw [Real.norm_eq_abs, abs_mul]
      have hrem : |Real.exp (-(h * s)) - 1 - -(h * s)| ≤ 2 * (s₂ ^ 2 * h ^ 2) := by
        have h1 := t09_exp_sub_lin_bound hhs_le
        have h2 : (-(h * s)) ^ 2 = s ^ 2 * h ^ 2 := by ring
        have h3 : s ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs_pos hs_icc.2 2
        rw [h2] at h1
        nlinarith [sq_nonneg h]
      calc |Real.exp (-(z * s)) * G s| * |Real.exp (-(h * s)) - 1 - -(h * s)|
          ≤ M * (2 * (s₂ ^ 2 * h ^ 2)) := mul_le_mul (hM s hs_icc) hrem (abs_nonneg _) hM_nn
        _ = 2 * M * s₂ ^ 2 * h ^ 2 := by ring
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs12)] at hint
    calc |∫ s in s₁..s₂, (Real.exp (-(z * s)) * G s) * (Real.exp (-(h * s)) - 1 - -(h * s))|
        ≤ 2 * M * s₂ ^ 2 * h ^ 2 * (s₂ - s₁) := hint
      _ = K * h ^ 2 := by dsimp only [K]; ring
  have hmul : K * h ^ 2 ≤ r * |h| := by
    rw [← sq_abs]
    have h1 : |h| ≤ r / (K + 1) := le_trans (le_of_lt hh) (min_le_right _ _)
    have h2 : (K + 1) * |h| ≤ r := (le_div_iff₀' (by linarith : 0 < K + 1)).mp h1
    nlinarith [abs_nonneg h]
  exact le_trans hnorm_le hmul

/-! ### Part 2 Construction: Iterated 3-Point Shift Operator -/

private noncomputable def t09_bump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private noncomputable def t09_g0 : ℝ → ℝ := deriv (t09_bump : ℝ → ℝ)

private noncomputable def t09_step (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun s => f (s - 2 * t09_d n) - 2 * t09_w n * f (s - t09_d n) + (t09_w n) ^ 2 * f s

private noncomputable def t09_g : ℕ → ℝ → ℝ
  | 0 => t09_g0
  | n + 1 => t09_step n (t09_g n)

private lemma t09_bump_supp {s : ℝ} (hs : s ∉ Set.Ioo (1 : ℝ) 2) : t09_bump s = 0 := by
  apply t09_bump.zero_of_le_dist
  change (1 / 2 : ℝ) ≤ dist s (3 / 2 : ℝ)
  rw [Real.dist_eq]
  by_contra hlt
  push Not at hlt
  have habs := abs_lt.mp hlt
  exact hs ⟨by linarith, by linarith⟩

private lemma t09_g0_contDiff : ContDiff ℝ (⊤ : ℕ∞) t09_g0 := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (t09_bump : ℝ → ℝ) := t09_bump.contDiff
  have hbo : ContDiffOn ℝ (⊤ : ℕ∞) (t09_bump : ℝ → ℝ) Set.univ := contDiffOn_univ.mpr hb
  exact contDiffOn_univ.mp (hbo.deriv_of_isOpen isOpen_univ (by simp))

private lemma t09_g0_supp {s : ℝ} (hs : s ∉ Set.Icc (1 : ℝ) 2) : t09_g0 s = 0 := by
  have hev : (t09_bump : ℝ → ℝ) =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
    have hopen : IsOpen ((Set.Icc (1 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
    filter_upwards [hopen.mem_nhds hs] with y hy
    exact t09_bump_supp fun hioo => hy ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
  dsimp only [t09_g0]
  rw [hev.deriv_eq, deriv_const]

private lemma t09_g0_laplace_zero : laplaceReal t09_g0 0 = 0 := by
  rw [t09_laplaceReal_eq_interval 0 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (fun s hs => t09_g0_supp hs)]
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul]
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (t09_bump : ℝ → ℝ) := t09_bump.contDiff
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := 2)
    (f := (t09_bump : ℝ → ℝ)) (f' := t09_g0)
    (fun x _ => (hb_sm.differentiable (by simp) x).hasDerivAt)
    ((t09_g0_contDiff.continuous).intervalIntegrable 1 2)
  rw [hftc, t09_bump_supp (by simp), t09_bump_supp (by simp), sub_self]

private lemma t09_g0_laplace_two_pos : 0 < laplaceReal t09_g0 2 := by
  rw [t09_laplaceReal_eq_interval 2 (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    (fun s hs => t09_g0_supp hs)]
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) (t09_bump : ℝ → ℝ) := t09_bump.contDiff
  have hb_cont : Continuous (t09_bump : ℝ → ℝ) := hb_sm.continuous
  have hg_cont : Continuous t09_g0 := t09_g0_contDiff.continuous
  have hibp : ∫ s in (1 : ℝ)..2, Real.exp (-(2 * s)) * t09_g0 s =
      2 * ∫ s in (1 : ℝ)..2, Real.exp (-(2 * s)) * t09_bump s := by
    let F : ℝ → ℝ := fun s => Real.exp (-(2 * s)) * t09_bump s
    have hF_deriv : ∀ s : ℝ, HasDerivAt F
        (-2 * Real.exp (-(2 * s)) * t09_bump s + Real.exp (-(2 * s)) * t09_g0 s) s := by
      intro s
      have h1 : HasDerivAt (fun t => Real.exp (-(2 * t))) (-2 * Real.exp (-(2 * s))) s := by
        have hlin : HasDerivAt (fun t => -(2 * t)) (-2) s := by
          convert ((hasDerivAt_id' s).const_mul (2 : ℝ)).fun_neg using 1; ring
        convert hlin.exp using 1; ring
      have h2 : HasDerivAt (t09_bump : ℝ → ℝ) (t09_g0 s) s :=
        (hb_sm.differentiable (by simp) s).hasDerivAt
      exact h1.fun_mul h2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := 2)
      (fun x _ => hF_deriv x)
      ((by fun_prop : Continuous _).intervalIntegrable 1 2)
    have hF1 : F 1 = 0 := by dsimp only [F]; rw [t09_bump_supp (by simp), mul_zero]
    have hF2 : F 2 = 0 := by dsimp only [F]; rw [t09_bump_supp (by simp), mul_zero]
    rw [hF2, hF1, sub_self] at hftc
    have hsplit : ∫ s in (1 : ℝ)..2, (-2 * Real.exp (-(2 * s)) * t09_bump s + Real.exp (-(2 * s)) * t09_g0 s) =
        (-2) * (∫ s in (1 : ℝ)..2, Real.exp (-(2 * s)) * t09_bump s) +
        (∫ s in (1 : ℝ)..2, Real.exp (-(2 * s)) * t09_g0 s) := by
      have hi1 : IntervalIntegrable (fun s => -2 * (Real.exp (-(2 * s)) * t09_bump s)) MeasureTheory.volume 1 2 :=
        (by fun_prop : Continuous _).intervalIntegrable 1 2
      have hi2 : IntervalIntegrable (fun s => Real.exp (-(2 * s)) * t09_g0 s) MeasureTheory.volume 1 2 :=
        (by fun_prop : Continuous _).intervalIntegrable 1 2
      have hrew : (fun s => -2 * Real.exp (-(2 * s)) * t09_bump s + Real.exp (-(2 * s)) * t09_g0 s) =
          fun s => (-2 * (Real.exp (-(2 * s)) * t09_bump s)) + (Real.exp (-(2 * s)) * t09_g0 s) := by
        funext s; ring
      rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    linarith
  rw [hibp]
  have hpos : 0 < ∫ s in (1 : ℝ)..2, Real.exp (-(2 * s)) * t09_bump s := by
    refine intervalIntegral.integral_pos (by norm_num : (1 : ℝ) < 2)
      ((by fun_prop : Continuous _).continuousOn)
      (fun s _ => mul_nonneg (Real.exp_nonneg _) t09_bump.nonneg)
      ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hb1 : t09_bump (3 / 2 : ℝ) = 1 :=
      t09_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by change (0 : ℝ) ≤ 1 / 4; norm_num))
    rw [hb1, mul_one]
    exact Real.exp_pos _
  linarith

private lemma t09_iteratedDeriv_shift {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℝ) :
    ∀ (m : ℕ) (s : ℝ), iteratedDeriv m (fun x => f (x - c)) s = iteratedDeriv m f (s - c) := by
  intro m
  induction m with
  | zero => intro s; simp
  | succ m ih =>
    intro s
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun x => f (x - c)) = fun x => iteratedDeriv m f (x - c) :=
      funext ih
    rw [hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv m f) (s - c) :=
      (hf.differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)) _
    have hsub : HasDerivAt (fun x : ℝ => x - c) 1 s := (hasDerivAt_id' s).sub_const c
    have hcomp := (hd.hasDerivAt.comp s hsub).deriv
    simpa [Function.comp_def] using hcomp

private lemma t09_g_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (t09_g n) := by
  induction n with
  | zero => exact t09_g0_contDiff
  | succ n ih =>
    dsimp only [t09_g, t09_step]
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s => t09_g n (s - 2 * t09_d n)) :=
      ih.comp (contDiff_id.sub contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun s => 2 * t09_w n * t09_g n (s - t09_d n)) :=
      contDiff_const.mul (ih.comp (contDiff_id.sub contDiff_const))
    have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun s => (t09_w n) ^ 2 * t09_g n s) :=
      contDiff_const.mul ih
    exact (h1.sub h2).add h3

private lemma t09_iteratedDeriv_g_succ (n m : ℕ) (s : ℝ) :
    iteratedDeriv m (t09_g (n + 1)) s =
      iteratedDeriv m (t09_g n) (s - 2 * t09_d n) -
        2 * t09_w n * iteratedDeriv m (t09_g n) (s - t09_d n) +
        (t09_w n) ^ 2 * iteratedDeriv m (t09_g n) s := by
  have hgn := t09_g_contDiff n
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => t09_g n (x - 2 * t09_d n)) :=
    hgn.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => 2 * t09_w n * t09_g n (x - t09_d n)) :=
    contDiff_const.mul (hgn.comp (contDiff_id.sub contDiff_const))
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => (t09_w n) ^ 2 * t09_g n x) :=
    contDiff_const.mul hgn
  have hm : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
  change iteratedDeriv m (fun x =>
      (t09_g n (x - 2 * t09_d n) - 2 * t09_w n * t09_g n (x - t09_d n)) +
      (t09_w n) ^ 2 * t09_g n x) s = _
  rw [iteratedDeriv_fun_add ((h1.sub h2).of_le hm).contDiffAt (h3.of_le hm).contDiffAt,
    iteratedDeriv_fun_sub (h1.of_le hm).contDiffAt (h2.of_le hm).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    t09_iteratedDeriv_shift hgn (2 * t09_d n),
    t09_iteratedDeriv_shift hgn (t09_d n)]

private lemma t09_g_supp (n : ℕ) :
    ∀ s : ℝ, s ∉ Set.Icc (1 : ℝ) (2 + 2 * ∑ k ∈ Finset.range n, t09_d k) → t09_g n s = 0 := by
  induction n with
  | zero =>
    intro s hs
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at hs
    exact t09_g0_supp hs
  | succ n ih =>
    intro s hs
    rw [Finset.sum_range_succ] at hs
    dsimp only [t09_g, t09_step]
    have hd_pos : 0 < t09_d n := t09_d_pos n
    have hnot : s < 1 ∨ 2 + 2 * (∑ k ∈ Finset.range n, t09_d k + t09_d n) < s := by
      by_contra h
      push Not at h
      exact hs ⟨h.1, h.2⟩
    rcases hnot with hlt | hgt
    · rw [ih (s - 2 * t09_d n) (fun hm => by linarith [hm.1]),
        ih (s - t09_d n) (fun hm => by linarith [hm.1]),
        ih s (fun hm => by linarith [hm.1])]
      ring
    · rw [ih (s - 2 * t09_d n) (fun hm => by linarith [hm.2]),
        ih (s - t09_d n) (fun hm => by linarith [hm.2]),
        ih s (fun hm => by linarith [hm.2])]
      ring

private lemma t09_g_supp_global (n : ℕ) :
    ∀ s : ℝ, s ∉ Set.Icc (1 : ℝ) (2 + 2 * ∑' k, t09_d k) → t09_g n s = 0 := by
  intro s hs
  apply t09_g_supp n s
  intro hmem
  have hle : ∑ k ∈ Finset.range n, t09_d k ≤ ∑' k, t09_d k :=
    t09_d_summable.sum_le_tsum (Finset.range n) (fun k _ => le_of_lt (t09_d_pos k))
  exact hs ⟨hmem.1, by linarith [hmem.2]⟩

private lemma t09_g0_deriv_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, |iteratedDeriv m t09_g0 s| ≤ C := by
  have hcont : Continuous (fun s => |iteratedDeriv m t09_g0 s|) :=
    (t09_g0_contDiff.continuous_iteratedDeriv m (by simp)).abs
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hcont.continuousOn
  refine ⟨|iteratedDeriv m t09_g0 s₀|, abs_nonneg _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (1 : ℝ) 2
  · exact hs₀ hs
  · have hev : t09_g0 =ᶠ[nhds s] (0 : ℝ → ℝ) := by
      filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hs] with y hy
      exact t09_g0_supp hy
    have hz : iteratedDeriv m t09_g0 s = 0 := by
      rw [Filter.EventuallyEq.iteratedDeriv_eq m hev]
      simp [iteratedDeriv_const_zero]
    rw [hz, abs_zero]
    exact abs_nonneg _

private lemma t09_g_deriv_uniform_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (s : ℝ), |iteratedDeriv m (t09_g n) s| ≤ B := by
  obtain ⟨C, hC_nn, hC⟩ := t09_g0_deriv_bound m
  have hstep : ∀ n : ℕ, ∀ s : ℝ,
      |iteratedDeriv m (t09_g n) s| ≤ (∏ k ∈ Finset.range n, (1 + t09_w k) ^ 2) * C := by
    intro n
    induction n with
    | zero =>
      intro s; simp only [Finset.range_zero, Finset.prod_empty, one_mul]
      exact hC s
    | succ n ih =>
      intro s
      rw [t09_iteratedDeriv_g_succ n m s, Finset.prod_range_succ]
      set Q : ℝ := (∏ k ∈ Finset.range n, (1 + t09_w k) ^ 2) * C
      have hQ_nn : 0 ≤ Q := mul_nonneg (Finset.prod_nonneg fun k _ => sq_nonneg _) hC_nn
      have h1 := ih (s - 2 * t09_d n)
      have h2 := ih (s - t09_d n)
      have h3 := ih s
      have hw : 0 < t09_w n := t09_w_pos n
      have htri1 := abs_add_le
        (iteratedDeriv m (t09_g n) (s - 2 * t09_d n) - 2 * t09_w n * iteratedDeriv m (t09_g n) (s - t09_d n))
        ((t09_w n) ^ 2 * iteratedDeriv m (t09_g n) s)
      have htri2 := abs_sub
        (iteratedDeriv m (t09_g n) (s - 2 * t09_d n))
        (2 * t09_w n * iteratedDeriv m (t09_g n) (s - t09_d n))
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t09_w n)] at htri2
      rw [abs_mul, abs_of_pos (by positivity : 0 < (t09_w n) ^ 2)] at htri1
      have hm2 : 2 * t09_w n * |iteratedDeriv m (t09_g n) (s - t09_d n)| ≤ 2 * t09_w n * Q :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hm3 : (t09_w n) ^ 2 * |iteratedDeriv m (t09_g n) s| ≤ (t09_w n) ^ 2 * Q :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      calc |iteratedDeriv m (t09_g n) (s - 2 * t09_d n) -
              2 * t09_w n * iteratedDeriv m (t09_g n) (s - t09_d n) +
              (t09_w n) ^ 2 * iteratedDeriv m (t09_g n) s|
          ≤ Q + 2 * t09_w n * Q + (t09_w n) ^ 2 * Q := by linarith
        _ = (∏ k ∈ Finset.range n, (1 + t09_w k) ^ 2) * (1 + t09_w n) ^ 2 * C := by
            dsimp only [Q]; ring
  refine ⟨Real.exp (2 * ∑' k, t09_w k) * C, mul_nonneg (Real.exp_nonneg _) hC_nn, fun n s => ?_⟩
  refine le_trans (hstep n s) (mul_le_mul_of_nonneg_right ?_ hC_nn)
  have hprod : ∏ k ∈ Finset.range n, (1 + t09_w k) ^ 2 ≤
      Real.exp (2 * ∑ k ∈ Finset.range n, t09_w k) := by
    calc ∏ k ∈ Finset.range n, (1 + t09_w k) ^ 2
        ≤ ∏ k ∈ Finset.range n, Real.exp (2 * t09_w k) := by
          gcongr with k _
          have h1 : 1 + t09_w k ≤ Real.exp (t09_w k) := by linarith [Real.add_one_le_exp (t09_w k)]
          have h2 := pow_le_pow_left₀ (by linarith [t09_w_pos k]) h1 2
          rw [← Real.exp_nat_mul] at h2
          simpa using h2
      _ = Real.exp (∑ k ∈ Finset.range n, 2 * t09_w k) := (Real.exp_sum _ _).symm
      _ = Real.exp (2 * ∑ k ∈ Finset.range n, t09_w k) := by rw [← Finset.mul_sum]
  refine le_trans hprod (Real.exp_le_exp.mpr ?_)
  have hsum := t09_w_summable.sum_le_tsum (Finset.range n) (fun k _ => le_of_lt (t09_w_pos k))
  linarith

private lemma t09_g_diff_summable_bound (m : ℕ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ n, 0 ≤ u n) ∧
      ∀ (n : ℕ) (s : ℝ),
        |iteratedDeriv m (t09_g (n + 1)) s - iteratedDeriv m (t09_g n) s| ≤ u n := by
  obtain ⟨B₀, hB₀_nn, hB₀⟩ := t09_g_deriv_uniform_bound m
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := t09_g_deriv_uniform_bound (m + 1)
  refine ⟨fun n => 2 * B₁ * t09_d n + 3 * B₀ * t09_w n,
    (t09_d_summable.mul_left (2 * B₁)).add (t09_w_summable.mul_left (3 * B₀)),
    fun n => by linarith [mul_nonneg (by positivity : 0 ≤ 2 * B₁) (le_of_lt (t09_d_pos n)),
      mul_nonneg (by positivity : 0 ≤ 3 * B₀) (le_of_lt (t09_w_pos n))],
    fun n s => ?_⟩
  rw [t09_iteratedDeriv_g_succ n m s]
  set f : ℝ → ℝ := iteratedDeriv m (t09_g n)
  have hf_diff : Differentiable ℝ f :=
    (t09_g_contDiff n).differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m)
  have hf_mvt : |f (s - 2 * t09_d n) - f s| ≤ 2 * B₁ * t09_d n := by
    have hnorm : ∀ x : ℝ, ‖deriv f x‖ ≤ B₁ := fun x => by
      rw [Real.norm_eq_abs]
      have : deriv f x = iteratedDeriv (m + 1) (t09_g n) x :=
        (congrFun (iteratedDeriv_succ (n := m) (f := t09_g n)) x).symm
      rw [this]
      exact hB₁ n x
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf_diff x)
      (fun x _ => hnorm x) convex_univ (Set.mem_univ s) (Set.mem_univ (s - 2 * t09_d n))
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      show s - 2 * t09_d n - s = -(2 * t09_d n) by ring, abs_neg,
      abs_of_pos (by linarith [t09_d_pos n] : 0 < 2 * t09_d n)] at hlip
    nlinarith
  have hrew : f (s - 2 * t09_d n) - 2 * t09_w n * f (s - t09_d n) + (t09_w n) ^ 2 * f s - f s =
      (f (s - 2 * t09_d n) - f s) - 2 * t09_w n * f (s - t09_d n) + (t09_w n) ^ 2 * f s := by ring
  rw [hrew]
  have hw_pos : 0 < t09_w n := t09_w_pos n
  have hw_le1 : t09_w n ≤ 1 := le_trans (t09_w_le_quarter n) (by norm_num)
  have htri1 := abs_add_le
    ((f (s - 2 * t09_d n) - f s) - 2 * t09_w n * f (s - t09_d n))
    ((t09_w n) ^ 2 * f s)
  have htri2 := abs_sub (f (s - 2 * t09_d n) - f s) (2 * t09_w n * f (s - t09_d n))
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * t09_w n)] at htri2
  rw [abs_mul, abs_of_pos (by positivity : 0 < (t09_w n) ^ 2)] at htri1
  have h2 : 2 * t09_w n * |f (s - t09_d n)| ≤ 2 * t09_w n * B₀ :=
    mul_le_mul_of_nonneg_left (hB₀ n _) (by positivity)
  have h3 : (t09_w n) ^ 2 * |f s| ≤ t09_w n * B₀ := by
    have hsq : (t09_w n) ^ 2 ≤ t09_w n := by nlinarith
    calc (t09_w n) ^ 2 * |f s| ≤ (t09_w n) ^ 2 * B₀ := mul_le_mul_of_nonneg_left (hB₀ n _) (sq_nonneg _)
      _ ≤ t09_w n * B₀ := mul_le_mul_of_nonneg_right hsq hB₀_nn
  linarith

private noncomputable def t09_G_deriv (m : ℕ) (s : ℝ) : ℝ :=
  iteratedDeriv m t09_g0 s +
    ∑' n : ℕ, (iteratedDeriv m (t09_g (n + 1)) s - iteratedDeriv m (t09_g n) s)

private lemma t09_G_deriv_tendstoUniformly (m : ℕ) :
    TendstoUniformly (fun n s => iteratedDeriv m (t09_g n) s) (t09_G_deriv m) Filter.atTop := by
  obtain ⟨u, hu_sum, hu_nn, hu_bd⟩ := t09_g_diff_summable_bound m
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htail : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, u (N + k)) Filter.atTop (nhds 0) := by
    have heq : ∀ N : ℕ, ∑' k : ℕ, u (N + k) = (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k := by
      intro N
      have hsplit := hu_sum.sum_add_tsum_nat_add N
      have hcomm : (∑' k : ℕ, u (N + k)) = ∑' k : ℕ, u (k + N) := by
        congr 1; ext k; rw [add_comm]
      linarith
    have hsub : Filter.Tendsto (fun N : ℕ => (∑' k : ℕ, u k) - ∑ k ∈ Finset.range N, u k)
        Filter.atTop (nhds ((∑' k : ℕ, u k) - ∑' k : ℕ, u k)) :=
      tendsto_const_nhds.sub hu_sum.hasSum.tendsto_sum_nat
    rw [sub_self] at hsub
    exact hsub.congr (fun N => (heq N).symm)
  have hev := (htail.eventually (gt_mem_nhds hε))
  filter_upwards [hev] with N hN s
  rw [Real.dist_eq]
  have hsum_s : Summable (fun n : ℕ => iteratedDeriv m (t09_g (n + 1)) s - iteratedDeriv m (t09_g n) s) :=
    Summable.of_norm_bounded hu_sum fun n => by rw [Real.norm_eq_abs]; exact hu_bd n s
  have htel : ∀ M : ℕ, iteratedDeriv m (t09_g M) s = iteratedDeriv m t09_g0 s +
      ∑ k ∈ Finset.range M, (iteratedDeriv m (t09_g (k + 1)) s - iteratedDeriv m (t09_g k) s) := by
    intro M
    induction M with
    | zero => simp [t09_g]
    | succ k ih => rw [Finset.sum_range_succ]; linarith
  have hdiff : t09_G_deriv m s - iteratedDeriv m (t09_g N) s =
      ∑' k : ℕ, (iteratedDeriv m (t09_g (N + k + 1)) s - iteratedDeriv m (t09_g (N + k)) s) := by
    dsimp only [t09_G_deriv]
    rw [htel N]
    have hsplit := hsum_s.sum_add_tsum_nat_add N
    have hcomm : (∑' k : ℕ, (iteratedDeriv m (t09_g (N + k + 1)) s - iteratedDeriv m (t09_g (N + k)) s)) =
        ∑' k : ℕ, (iteratedDeriv m (t09_g (k + N + 1)) s - iteratedDeriv m (t09_g (k + N)) s) := by
      congr 1; ext k; rw [add_comm N k]
    linarith
  rw [hdiff]
  have hnorm_tsum : |∑' k : ℕ, (iteratedDeriv m (t09_g (N + k + 1)) s - iteratedDeriv m (t09_g (N + k)) s)| ≤
      ∑' k : ℕ, u (N + k) := by
    have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ =>
      iteratedDeriv m (t09_g (N + k + 1)) s - iteratedDeriv m (t09_g (N + k)) s)
      ((hsum_s.comp_injective (add_right_injective N)).norm)
    rw [Real.norm_eq_abs] at h1
    refine le_trans h1 ?_
    refine Summable.tsum_le_tsum (fun k => ?_) ((hsum_s.comp_injective (add_right_injective N)).norm)
      (hu_sum.comp_injective (add_right_injective N))
    rw [Real.norm_eq_abs]
    exact hu_bd (N + k) s
  exact lt_of_le_of_lt hnorm_tsum hN

private lemma t09_G_deriv_continuous (m : ℕ) : Continuous (t09_G_deriv m) :=
  (t09_G_deriv_tendstoUniformly m).continuous
    ((Filter.Eventually.of_forall fun n => (t09_g_contDiff n).continuous_iteratedDeriv m (by simp)).frequently)

private lemma t09_G_deriv_hasDerivAt (m : ℕ) (s : ℝ) :
    HasDerivAt (t09_G_deriv m) (t09_G_deriv (m + 1) s) s := by
  have hint_eq : ∀ x : ℝ, t09_G_deriv m x = t09_G_deriv m 0 + ∫ u in (0 : ℝ)..x, t09_G_deriv (m + 1) u := by
    intro x
    have hftc : ∀ n : ℕ, iteratedDeriv m (t09_g n) x - iteratedDeriv m (t09_g n) 0 =
        ∫ u in (0 : ℝ)..x, iteratedDeriv (m + 1) (t09_g n) u := fun n => by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt (iteratedDeriv m (t09_g n)) (iteratedDeriv (m + 1) (t09_g n) u) u := fun u _ => by
        rw [iteratedDeriv_succ]
        exact ((t09_g_contDiff n).differentiable_iteratedDeriv m (by exact_mod_cast ENat.natCast_lt_top m) u).hasDerivAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((t09_g_contDiff n).continuous_iteratedDeriv (m + 1) (by simp)).intervalIntegrable 0 x)).symm
    have hlhs : Filter.Tendsto (fun n : ℕ => iteratedDeriv m (t09_g n) x - iteratedDeriv m (t09_g n) 0)
        Filter.atTop (nhds (t09_G_deriv m x - t09_G_deriv m 0)) :=
      ((t09_G_deriv_tendstoUniformly m).tendsto_at x).sub ((t09_G_deriv_tendstoUniformly m).tendsto_at 0)
    have hrhs : Filter.Tendsto (fun n : ℕ => ∫ u in (0 : ℝ)..x, iteratedDeriv (m + 1) (t09_g n) u)
        Filter.atTop (nhds (∫ u in (0 : ℝ)..x, t09_G_deriv (m + 1) u)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hu := (Metric.tendstoUniformly_iff.mp (t09_G_deriv_tendstoUniformly (m + 1)))
        (ε / (|x| + 1)) (div_pos hε (by positivity))
      rw [Filter.eventually_atTop] at hu
      obtain ⟨N, hN⟩ := hu
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hsub : (∫ u in (0 : ℝ)..x, iteratedDeriv (m + 1) (t09_g n) u) -
          (∫ u in (0 : ℝ)..x, t09_G_deriv (m + 1) u) =
          ∫ u in (0 : ℝ)..x, (iteratedDeriv (m + 1) (t09_g n) u - t09_G_deriv (m + 1) u) := by
        rw [intervalIntegral.integral_sub
          (((t09_g_contDiff n).continuous_iteratedDeriv (m + 1) (by simp)).intervalIntegrable 0 x)
          ((t09_G_deriv_continuous (m + 1)).intervalIntegrable 0 x)]
      rw [hsub]
      have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) x,
          ‖iteratedDeriv (m + 1) (t09_g n) u - t09_G_deriv (m + 1) u‖ ≤ ε / (|x| + 1) := by
        intro u _
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact le_of_lt (by simpa [Real.dist_eq] using hN n hn u)
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [Real.norm_eq_abs, sub_zero] at hint
      calc |∫ u in (0 : ℝ)..x, (iteratedDeriv (m + 1) (t09_g n) u - t09_G_deriv (m + 1) u)|
          ≤ ε / (|x| + 1) * |x| := hint
        _ < ε / (|x| + 1) * (|x| + 1) := by
            apply mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have heq := tendsto_nhds_unique hlhs (hrhs.congr (fun n => (hftc n).symm))
    linarith
  have hfun : t09_G_deriv m = fun x => t09_G_deriv m 0 + ∫ u in (0 : ℝ)..x, t09_G_deriv (m + 1) u :=
    funext hint_eq
  rw [hfun]
  have hftc_d : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, t09_G_deriv (m + 1) u) (t09_G_deriv (m + 1) s) s :=
    intervalIntegral.integral_hasDerivAt_right
      ((t09_G_deriv_continuous (m + 1)).intervalIntegrable 0 s)
      ((t09_G_deriv_continuous (m + 1)).stronglyMeasurableAtFilter _ _)
      (t09_G_deriv_continuous (m + 1)).continuousAt
  simpa using (hasDerivAt_const s (t09_G_deriv m 0)).fun_add hftc_d

private lemma t09_G_contDiff : ContDiff ℝ (⊤ : ℕ∞) (t09_G_deriv 0) := by
  have hall : ∀ (k m : ℕ), ContDiff ℝ (k : WithTop ℕ∞) (t09_G_deriv m) := by
    intro k
    induction k with
    | zero => intro m; exact contDiff_zero.mpr (t09_G_deriv_continuous m)
    | succ k ih =>
      intro m
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (t09_G_deriv_hasDerivAt m x).differentiableAt, fun htop => absurd htop (by simp), ?_⟩
      have hdeq : deriv (t09_G_deriv m) = t09_G_deriv (m + 1) :=
        funext fun x => (t09_G_deriv_hasDerivAt m x).deriv
      rw [hdeq]
      exact ih (m + 1)
  exact contDiff_infty.mpr fun k => by simpa using hall k 0

private lemma t09_g_laplace_formula (n : ℕ) (z : ℝ) :
    laplaceReal (t09_g n) z =
      (∏ k ∈ Finset.range n, (Real.exp (-(z * t09_d k)) - t09_w k) ^ 2) * laplaceReal t09_g0 z := by
  induction n with
  | zero => simp [t09_g]
  | succ n ih =>
    rw [Finset.prod_range_succ]
    set s₂ : ℝ := 2 + 2 * ∑' k, t09_d k
    have hs₂ : (1 : ℝ) < s₂ := by
      have hpos : 0 < ∑' k, t09_d k := t09_d_summable.tsum_pos (fun k => le_of_lt (t09_d_pos k)) 0 (t09_d_pos 0)
      linarith
    have hgn_supp := t09_g_supp_global n
    have hgn1_supp := t09_g_supp_global (n + 1)
    have h1_supp : ∀ s, s ∉ Set.Icc (1 : ℝ) s₂ → t09_g n (s - 2 * t09_d n) = 0 := by
      intro s hs
      have h := t09_g_supp n (s - 2 * t09_d n)
      apply h
      intro hmem
      have hle : ∑ k ∈ Finset.range n, t09_d k + t09_d n ≤ ∑' k, t09_d k := by
        rw [← Finset.sum_range_succ]
        exact t09_d_summable.sum_le_tsum (Finset.range (n + 1)) (fun k _ => le_of_lt (t09_d_pos k))
      exact hs ⟨by linarith [hmem.1, t09_d_pos n], by linarith [hmem.2]⟩
    have h2_supp : ∀ s, s ∉ Set.Icc (1 : ℝ) s₂ → t09_g n (s - t09_d n) = 0 := by
      intro s hs
      have h := t09_g_supp n (s - t09_d n)
      apply h
      intro hmem
      have hle : ∑ k ∈ Finset.range n, t09_d k + t09_d n ≤ ∑' k, t09_d k := by
        rw [← Finset.sum_range_succ]
        exact t09_d_summable.sum_le_tsum (Finset.range (n + 1)) (fun k _ => le_of_lt (t09_d_pos k))
      exact hs ⟨by linarith [hmem.1, t09_d_pos n], by linarith [hmem.2, t09_d_pos n]⟩
    have hsplit : laplaceReal (t09_g (n + 1)) z =
        laplaceReal (fun s => t09_g n (s - 2 * t09_d n)) z -
          2 * t09_w n * laplaceReal (fun s => t09_g n (s - t09_d n)) z +
          (t09_w n) ^ 2 * laplaceReal (t09_g n) z := by
      rw [t09_laplaceReal_eq_interval z (by norm_num) hs₂ hgn1_supp,
        t09_laplaceReal_eq_interval z (by norm_num) hs₂ h1_supp,
        t09_laplaceReal_eq_interval z (by norm_num) hs₂ h2_supp,
        t09_laplaceReal_eq_interval z (by norm_num) hs₂ hgn_supp]
      have hc : Continuous (t09_g n) := (t09_g_contDiff n).continuous
      have hi1 : IntervalIntegrable (fun s => Real.exp (-(z * s)) * t09_g n (s - 2 * t09_d n)) MeasureTheory.volume 1 s₂ :=
        (by fun_prop : Continuous _).intervalIntegrable 1 s₂
      have hi2 : IntervalIntegrable (fun s => 2 * t09_w n * (Real.exp (-(z * s)) * t09_g n (s - t09_d n))) MeasureTheory.volume 1 s₂ :=
        (by fun_prop : Continuous _).intervalIntegrable 1 s₂
      have hi3 : IntervalIntegrable (fun s => (t09_w n) ^ 2 * (Real.exp (-(z * s)) * t09_g n s)) MeasureTheory.volume 1 s₂ :=
        (by fun_prop : Continuous _).intervalIntegrable 1 s₂
      have hrew : (fun s => Real.exp (-(z * s)) * t09_g (n + 1) s) =
          fun s => (Real.exp (-(z * s)) * t09_g n (s - 2 * t09_d n) -
            2 * t09_w n * (Real.exp (-(z * s)) * t09_g n (s - t09_d n))) +
            (t09_w n) ^ 2 * (Real.exp (-(z * s)) * t09_g n s) := by
        funext s; dsimp only [t09_g, t09_step]; ring
      rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hsplit,
      t09_laplaceReal_shift z (by norm_num) hs₂ (by linarith [t09_d_pos n]) hgn_supp,
      t09_laplaceReal_shift z (by norm_num) hs₂ (le_of_lt (t09_d_pos n)) hgn_supp,
      ih]
    have hexp2 : Real.exp (-(z * (2 * t09_d n))) = (Real.exp (-(z * t09_d n))) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [hexp2]; ring

private lemma t09_exp_neg_two_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  let ψ : ℝ → ℝ := fun t => 1 - t - Real.exp (-(2 * t))
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (2 * Real.exp (-(2 * t)) - 1) t := fun t => by
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    have hlin : HasDerivAt (fun s => -(2 * s)) (-2) t := by
      convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg using 1; ring
    have h2 : HasDerivAt (fun s => Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t := by
      convert hlin.exp using 1; ring
    convert h1.fun_sub h2 using 1; ring
  have h2_le_e : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp (1 : ℝ)]
    exact Real.log_le_log (by norm_num) h2_le_e
  have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set x₀ : ℝ := Real.log 2 / 2
  have hx₀_ge : 0 ≤ x₀ := by positivity
  have hx₀_le : x₀ ≤ 1 / 2 := by dsimp only [x₀]; linarith
  suffices hnn : 0 ≤ ψ x by dsimp only [ψ] at hnn; linarith
  by_cases hle : x ≤ x₀
  · have hmono : MonotoneOn ψ (Set.Icc 0 x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hψ_deriv t).deriv]
      rw [interior_Icc] at ht
      have h1 : Real.exp (-(2 * x₀)) ≤ Real.exp (-(2 * t)) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have h2 : Real.exp (-(2 * x₀)) = 1 / 2 := by
        dsimp only [x₀]
        rw [show -(2 * (Real.log 2 / 2)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      linarith
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hmono ⟨le_rfl, hx₀_ge⟩ ⟨hx0, hle⟩ hx0
  · push Not at hle
    have hanti : AntitoneOn ψ (Set.Icc x₀ (1 / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [(hψ_deriv t).deriv]
      rw [interior_Icc] at ht
      have h1 : Real.exp (-(2 * t)) ≤ Real.exp (-(2 * x₀)) := Real.exp_le_exp.mpr (by linarith [ht.1])
      have h2 : Real.exp (-(2 * x₀)) = 1 / 2 := by
        dsimp only [x₀]
        rw [show -(2 * (Real.log 2 / 2)) = -Real.log 2 by ring, Real.exp_neg, Real.exp_log (by norm_num), one_div]
      linarith
    have hhalf : 0 ≤ ψ (1 / 2) := by
      dsimp only [ψ]
      rw [show -(2 * (1 / 2 : ℝ)) = -(1 : ℝ) by norm_num, Real.exp_neg]
      have hinv : (Real.exp (1 : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 2)]
        exact h2_le_e
      linarith
    exact le_trans hhalf (hanti ⟨le_of_lt hle, hx1⟩ ⟨hx₀_le, le_rfl⟩ hx1)

private lemma t09_exists_perturbation :
    ∃ (G : ℝ → ℝ) (s₁ s₂ : ℝ),
      0 < s₁ ∧ s₁ < s₂ ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) ∧
      laplaceReal G 0 = 0 ∧
      0 < laplaceReal G 2 ∧
      (∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z) := by
  set G : ℝ → ℝ := t09_G_deriv 0
  set s₂ : ℝ := 2 + 2 * ∑' k, t09_d k
  have hs₂ : (1 : ℝ) < s₂ := by
    have hpos : 0 < ∑' k, t09_d k := t09_d_summable.tsum_pos (fun k => le_of_lt (t09_d_pos k)) 0 (t09_d_pos 0)
    linarith
  have hG_cont : Continuous G := t09_G_deriv_continuous 0
  have hG_supp : ∀ s : ℝ, s ∉ Set.Icc (1 : ℝ) s₂ → G s = 0 := by
    intro s hs
    have ht := (t09_G_deriv_tendstoUniformly 0).tendsto_at s
    have hzero : Filter.Tendsto (fun n : ℕ => t09_g n s) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n => (t09_g_supp_global n s hs).symm
    exact tendsto_nhds_unique ht hzero
  have hG_lap_tendsto : ∀ z : ℝ,
      Filter.Tendsto (fun n : ℕ => laplaceReal (t09_g n) z) Filter.atTop (nhds (laplaceReal G z)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := max (Real.exp (-(z * 1))) (Real.exp (-(z * s₂))) + 1
    have hM_pos : 0 < M := by positivity
    have hu := (Metric.tendstoUniformly_iff.mp (t09_G_deriv_tendstoUniformly 0))
      (ε / (2 * M * (s₂ - 1))) (div_pos hε (by positivity))
    rw [Filter.eventually_atTop] at hu
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, t09_laplaceReal_eq_interval z (by norm_num) hs₂ (t09_g_supp_global n),
      t09_laplaceReal_eq_interval z (by norm_num) hs₂ hG_supp]
    have hc_n : Continuous (t09_g n) := (t09_g_contDiff n).continuous
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 1 s₂)
      ((by fun_prop : Continuous _).intervalIntegrable 1 s₂)]
    have hbd : ∀ s ∈ Set.uIoc (1 : ℝ) s₂,
        ‖Real.exp (-(z * s)) * t09_g n s - Real.exp (-(z * s)) * G s‖ ≤
          M * (ε / (2 * M * (s₂ - 1))) := by
      intro s hs
      rw [Set.uIoc_of_le (le_of_lt hs₂)] at hs
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(z * s)) ≤ M := by
        by_cases hz : 0 ≤ z
        · have : Real.exp (-(z * s)) ≤ Real.exp (-(z * 1)) := Real.exp_le_exp.mpr (by nlinarith [hs.1])
          linarith [le_max_left (Real.exp (-(z * 1))) (Real.exp (-(z * s₂)))]
        · push Not at hz
          have : Real.exp (-(z * s)) ≤ Real.exp (-(z * s₂)) := Real.exp_le_exp.mpr (by nlinarith [hs.2])
          linarith [le_max_right (Real.exp (-(z * 1))) (Real.exp (-(z * s₂)))]
      have hdiff_lt : |t09_g n s - G s| < ε / (2 * M * (s₂ - 1)) := by
        rw [abs_sub_comm]
        simpa [Real.dist_eq, iteratedDeriv_zero] using hN n hn s
      exact mul_le_mul hexp_le (le_of_lt hdiff_lt) (abs_nonneg _) (le_of_lt hM_pos)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s₂ - 1)] at hint
    have heq : M * (ε / (2 * M * (s₂ - 1))) * (s₂ - 1) = ε / 2 := by
      field_simp [ne_of_gt hM_pos, ne_of_gt (show 0 < s₂ - 1 by linarith)]
    linarith
  have hG_dlap_tendsto : ∀ z : ℝ,
      Filter.Tendsto (fun n : ℕ => ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * t09_g n s)
        Filter.atTop (nhds (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * G s)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℝ := s₂ * (max (Real.exp (-(z * 1))) (Real.exp (-(z * s₂))) + 1)
    have hM_pos : 0 < M := by positivity
    have hu := (Metric.tendstoUniformly_iff.mp (t09_G_deriv_tendstoUniformly 0))
      (ε / (2 * M * (s₂ - 1))) (div_pos hε (by positivity))
    rw [Filter.eventually_atTop] at hu
    obtain ⟨N, hN⟩ := hu
    refine ⟨N, fun n hn => ?_⟩
    have hgn_s : ∀ s : ℝ, s ∉ Set.Icc (1 : ℝ) s₂ → s * Real.exp (-(z * s)) * t09_g n s = 0 :=
      fun s hs => by rw [t09_g_supp_global n s hs, mul_zero]
    have hG_s : ∀ s : ℝ, s ∉ Set.Icc (1 : ℝ) s₂ → s * Real.exp (-(z * s)) * G s = 0 :=
      fun s hs => by rw [hG_supp s hs, mul_zero]
    rw [Real.dist_eq, t09_setIntegral_Ioi_eq_interval (by norm_num) hs₂ hgn_s,
      t09_setIntegral_Ioi_eq_interval (by norm_num) hs₂ hG_s]
    have hc_n : Continuous (t09_g n) := (t09_g_contDiff n).continuous
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 1 s₂)
      ((by fun_prop : Continuous _).intervalIntegrable 1 s₂)]
    have hbd : ∀ s ∈ Set.uIoc (1 : ℝ) s₂,
        ‖s * Real.exp (-(z * s)) * t09_g n s - s * Real.exp (-(z * s)) * G s‖ ≤
          M * (ε / (2 * M * (s₂ - 1))) := by
      intro s hs
      rw [Set.uIoc_of_le (le_of_lt hs₂)] at hs
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos (by linarith [hs.1]), abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(z * s)) ≤ max (Real.exp (-(z * 1))) (Real.exp (-(z * s₂))) + 1 := by
        by_cases hz : 0 ≤ z
        · have : Real.exp (-(z * s)) ≤ Real.exp (-(z * 1)) := Real.exp_le_exp.mpr (by nlinarith [hs.1])
          linarith [le_max_left (Real.exp (-(z * 1))) (Real.exp (-(z * s₂)))]
        · push Not at hz
          have : Real.exp (-(z * s)) ≤ Real.exp (-(z * s₂)) := Real.exp_le_exp.mpr (by nlinarith [hs.2])
          linarith [le_max_right (Real.exp (-(z * 1))) (Real.exp (-(z * s₂)))]
      have hs_exp : s * Real.exp (-(z * s)) ≤ M := by
        dsimp only [M]
        exact mul_le_mul hs.2 hexp_le (Real.exp_nonneg _) (by linarith)
      have hdiff_lt : |t09_g n s - G s| < ε / (2 * M * (s₂ - 1)) := by
        rw [abs_sub_comm]
        simpa [Real.dist_eq, iteratedDeriv_zero] using hN n hn s
      exact mul_le_mul hs_exp (le_of_lt hdiff_lt) (abs_nonneg _) (le_of_lt hM_pos)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < s₂ - 1)] at hint
    have heq : M * (ε / (2 * M * (s₂ - 1))) * (s₂ - 1) = ε / 2 := by
      field_simp [ne_of_gt hM_pos, ne_of_gt (show 0 < s₂ - 1 by linarith)]
    linarith
  have hG_lap0 : laplaceReal G 0 = 0 := by
    have hzero : Filter.Tendsto (fun n : ℕ => laplaceReal (t09_g n) 0) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr fun n => by rw [t09_g_laplace_formula, t09_g0_laplace_zero, mul_zero]
    exact tendsto_nhds_unique (hG_lap_tendsto 0) hzero
  have hG_lap2_pos : 0 < laplaceReal G 2 := by
    let r : ℕ → ℝ := fun k => 2 * t09_d k + t09_w k
    have hr_sum : Summable r := (t09_d_summable.mul_left 2).add t09_w_summable
    have hr_pos : ∀ k, 0 < r k := fun k => by dsimp only [r]; linarith [t09_d_pos k, t09_w_pos k]
    have hr_tend : Filter.Tendsto r Filter.atTop (nhds 0) := hr_sum.tendsto_atTop_zero
    have hev := hr_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K₀, hK₀⟩ := hev
    let a : ℕ → ℝ := fun k => (Real.exp (-(2 * t09_d k)) - t09_w k) ^ 2
    have ha_pos : ∀ k : ℕ, 0 < a k := by
      intro k
      apply sq_pos_of_ne_zero
      intro heq
      have h1 : Real.exp (-(2 * t09_d k)) = Real.exp (-(t09_alpha k * t09_d k)) := by
        rw [t09_exp_alpha_d]; linarith
      have h2 : -(2 * t09_d k) = -(t09_alpha k * t09_d k) := Real.exp_injective h1
      have hd_ne : t09_d k ≠ 0 := ne_of_gt (t09_d_pos k)
      have h3 : t09_alpha k = 2 := by
        have : (t09_alpha k - 2) * t09_d k = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · linarith
        · exact absurd h hd_ne
      exact t09_alpha_ne_two k h3
    have ha_tail : ∀ k : ℕ, K₀ ≤ k → Real.exp (-(4 * r k)) ≤ a k := by
      intro k hk
      have hrk_le : r k ≤ 1 / 2 := le_of_lt (hK₀ k hk)
      have h1 : 1 - 2 * t09_d k ≤ Real.exp (-(2 * t09_d k)) := by
        linarith [Real.add_one_le_exp (-(2 * t09_d k))]
      have h2 : 1 - r k ≤ Real.exp (-(2 * t09_d k)) - t09_w k := by dsimp only [r]; linarith
      have h3 : Real.exp (-(2 * r k)) ≤ 1 - r k := t09_exp_neg_two_le_one_sub (le_of_lt (hr_pos k)) hrk_le
      have h4 : Real.exp (-(2 * r k)) ≤ Real.exp (-(2 * t09_d k)) - t09_w k := le_trans h3 h2
      have hsq := pow_le_pow_left₀ (Real.exp_nonneg _) h4 2
      have hexp4 : Real.exp (-(2 * r k)) ^ 2 = Real.exp (-(4 * r k)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hexp4] at hsq
      exact hsq
    set c_lo : ℝ := (∏ k ∈ Finset.range K₀, a k) * Real.exp (-(4 * ∑' k, r k)) * laplaceReal t09_g0 2
    have hc_lo_pos : 0 < c_lo := by
      have hprod_pos : 0 < ∏ k ∈ Finset.range K₀, a k := Finset.prod_pos fun k _ => ha_pos k
      exact mul_pos (mul_pos hprod_pos (Real.exp_pos _)) t09_g0_laplace_two_pos
    have hge_ev : ∀ n : ℕ, K₀ ≤ n → c_lo ≤ laplaceReal (t09_g n) 2 := by
      intro n hn
      rw [t09_g_laplace_formula]
      have hprod_split : ∏ k ∈ Finset.range n, a k =
          (∏ k ∈ Finset.range K₀, a k) * ∏ k ∈ Finset.Ico K₀ n, a k := by
        rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
          rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
        congr 1
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have htail_ge : Real.exp (-(4 * ∑' k, r k)) ≤ ∏ k ∈ Finset.Ico K₀ n, a k := by
        have h1 : Real.exp (-(4 * ∑ k ∈ Finset.Ico K₀ n, r k)) ≤ ∏ k ∈ Finset.Ico K₀ n, a k := by
          have hexp_prod : Real.exp (-(4 * ∑ k ∈ Finset.Ico K₀ n, r k)) =
              ∏ k ∈ Finset.Ico K₀ n, Real.exp (-(4 * r k)) := by
            rw [← Real.exp_sum]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          rw [hexp_prod]
          gcongr with k hk
          exact ha_tail k (Finset.mem_Ico.mp hk).1
        refine le_trans ?_ h1
        apply Real.exp_le_exp.mpr
        have hsum := hr_sum.sum_le_tsum (Finset.Ico K₀ n) (fun k _ => le_of_lt (hr_pos k))
        linarith
      have hprod_pos : 0 ≤ ∏ k ∈ Finset.range K₀, a k := Finset.prod_nonneg fun k _ => le_of_lt (ha_pos k)
      have hmul1 : (∏ k ∈ Finset.range K₀, a k) * Real.exp (-(4 * ∑' k, r k)) ≤
          ∏ k ∈ Finset.range n, a k := by
        rw [hprod_split]
        exact mul_le_mul_of_nonneg_left htail_ge hprod_pos
      exact mul_le_mul_of_nonneg_right hmul1 (le_of_lt t09_g0_laplace_two_pos)
    have hle_lim : c_lo ≤ laplaceReal G 2 :=
      ge_of_tendsto (hG_lap_tendsto 2) (Filter.eventually_atTop.mpr ⟨K₀, hge_ev⟩)
    exact lt_of_lt_of_le hc_lo_pos hle_lim
  have hG_Zset : ∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z := by
    intro z hz
    obtain ⟨k₀, hk₀⟩ := t09_mem_Zset_exists hz
    have hfac0 : Real.exp (-(z * t09_d k₀)) - t09_w k₀ = 0 := by
      rw [← hk₀, t09_exp_alpha_d, sub_self]
    have hgn_zero : ∀ n : ℕ, k₀ < n → laplaceReal (t09_g n) z = 0 := by
      intro n hn
      rw [t09_g_laplace_formula]
      have hprod0 : ∏ k ∈ Finset.range n, (Real.exp (-(z * t09_d k)) - t09_w k) ^ 2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by rw [hfac0]; ring)
      rw [hprod0, zero_mul]
    have hlap0 : laplaceReal G z = 0 := by
      have hzero : Filter.Tendsto (fun n : ℕ => laplaceReal (t09_g n) z) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k₀ + 1, fun n hn => (hgn_zero n (by omega)).symm⟩)
      exact tendsto_nhds_unique (hG_lap_tendsto z) hzero
    have hd_gn_zero : ∀ n : ℕ, k₀ < n →
        ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * t09_g n s = 0 := by
      intro n hn
      have h1 := t09_laplaceReal_hasDerivAt z (by norm_num : (0 : ℝ) < 1) hs₂
        (t09_g_contDiff n).continuous (t09_g_supp_global n)
      have h2 : HasDerivAt (laplaceReal (t09_g n)) 0 z := by
        have hfun : laplaceReal (t09_g n) = fun w =>
            ((Real.exp (-(w * t09_d k₀)) - t09_w k₀) ^ 2) *
              ((∏ k ∈ (Finset.range n).erase k₀, (Real.exp (-(w * t09_d k)) - t09_w k) ^ 2) *
                laplaceReal t09_g0 w) := by
          funext w
          rw [t09_g_laplace_formula, ← Finset.mul_prod_erase (Finset.range n) _ (Finset.mem_range.mpr hn)]
          ring
        rw [hfun]
        have hf_d : HasDerivAt (fun w => (Real.exp (-(w * t09_d k₀)) - t09_w k₀) ^ 2) 0 z := by
          have hlin : HasDerivAt (fun w => -(w * t09_d k₀)) (-t09_d k₀) z := by
            convert ((hasDerivAt_id' z).mul_const (t09_d k₀)).fun_neg using 1; ring
          have hexp := hlin.exp.sub_const (t09_w k₀)
          have hsq := hexp.pow 2
          rw [hfac0] at hsq
          convert hsq using 1; ring
        have hg_diff : DifferentiableAt ℝ (fun w =>
            (∏ k ∈ (Finset.range n).erase k₀, (Real.exp (-(w * t09_d k)) - t09_w k) ^ 2) *
              laplaceReal t09_g0 w) z := by
          have hprod_diff : DifferentiableAt ℝ (fun w =>
              ∏ k ∈ (Finset.range n).erase k₀, (Real.exp (-(w * t09_d k)) - t09_w k) ^ 2) z := by
            fun_prop
          have hl0_diff : DifferentiableAt ℝ (laplaceReal t09_g0) z :=
            (t09_laplaceReal_hasDerivAt z (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
              t09_g0_contDiff.continuous (fun s hs => t09_g0_supp hs)).differentiableAt
          exact hprod_diff.mul hl0_diff
        have hmul := hf_d.fun_mul hg_diff.hasDerivAt
        have hval0 : (Real.exp (-(z * t09_d k₀)) - t09_w k₀) ^ 2 = 0 := by rw [hfac0]; ring
        rw [hval0] at hmul
        simpa using hmul
      have heq := h1.unique h2
      linarith
    have hd_G_zero : ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * G s = 0 := by
      have hzero : Filter.Tendsto
          (fun n : ℕ => ∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(z * s)) * t09_g n s)
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k₀ + 1, fun n hn => (hd_gn_zero n (by omega)).symm⟩)
      exact tendsto_nhds_unique (hG_dlap_tendsto z) hzero
    have hderiv_G := t09_laplaceReal_hasDerivAt z (by norm_num : (0 : ℝ) < 1) hs₂ hG_cont hG_supp
    rw [hd_G_zero, neg_zero] at hderiv_G
    exact ⟨hlap0, hderiv_G⟩
  exact ⟨G, 1, s₂, zero_lt_one, hs₂, t09_G_contDiff, hG_supp, hG_lap0, hG_lap2_pos, hG_Zset⟩

/-! ### Part 3: All-`n` Single-Locus Moment Invariance -/

private lemma t09_bilinear_inner_integrable {b_i b_j : ℝ} (hbj : 0 < b_j)
    {A B : ℝ → ℝ} (hB_cont : Continuous B) (hB_bd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |B t| ≤ M)
    (s : ℝ) (hs : 0 ≤ s) :
    MeasureTheory.IntegrableOn
      (fun t => Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t) (Set.Ioi s) := by
  obtain ⟨M, hM⟩ := hB_bd
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (B 0)) (hM 0 le_rfl)
  have hdom0 : MeasureTheory.IntegrableOn
      (fun t => (|A s| * M * Real.exp (-(b_i - b_j) * s)) * Real.exp ((-b_j) * t)) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (by linarith : -b_j < 0) s).const_mul _
  refine hdom0.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_trans hs (le_of_lt ht)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-(b_i * s + b_j * (t - s))) =
      Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  have h1 : |B t| ≤ M := hM t ht0
  calc Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) * |A s| * |B t|
      ≤ Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) * |A s| * M :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = |A s| * M * Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) := by ring

private lemma t09_bilinear_outer_integrable {b_i b_j : ℝ} (hbi : 0 < b_i) (hbj : 0 < b_j)
    {A B : ℝ → ℝ} (hA_cont : Continuous A) (hB_cont : Continuous B)
    (hA_bd : ∃ MA : ℝ, ∀ t : ℝ, 0 ≤ t → |A t| ≤ MA)
    (hB_bd : ∃ MB : ℝ, ∀ t : ℝ, 0 ≤ t → |B t| ≤ MB) :
    MeasureTheory.IntegrableOn
      (fun s => ∫ t in Set.Ioi s, Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t)
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨MA, hMA⟩ := hA_bd
  obtain ⟨MB, hMB⟩ := hB_bd
  have hMA_nn : 0 ≤ MA := le_trans (abs_nonneg (A 0)) (hMA 0 le_rfl)
  have hMB_nn : 0 ≤ MB := le_trans (abs_nonneg (B 0)) (hMB 0 le_rfl)
  have hf_int0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp ((-b_j) * t) * B t) (Set.Ioi (0 : ℝ)) := by
    have hdom0 := (integrableOn_exp_mul_Ioi (by linarith : -b_j < 0) 0).const_mul MB
    refine hdom0.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp ((-b_j) * t) * |B t| ≤ Real.exp ((-b_j) * t) * MB :=
          mul_le_mul_of_nonneg_left (hMB t (le_of_lt ht)) (Real.exp_nonneg _)
      _ = MB * Real.exp ((-b_j) * t) := mul_comm _ _
  have hsplit_s : ∀ s : ℝ, 0 ≤ s →
      (∫ t in Set.Ioi s, Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t) =
        A s * Real.exp (-(b_i - b_j) * s) *
          ((∫ t in Set.Ioi (0 : ℝ), Real.exp ((-b_j) * t) * B t) -
            ∫ t in (0 : ℝ)..s, Real.exp ((-b_j) * t) * B t) := by
    intro s hs
    have hfac : (fun t => Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t) =
        fun t => (A s * Real.exp (-(b_i - b_j) * s)) * (Real.exp ((-b_j) * t) * B t) := by
      funext t
      have hexp : Real.exp (-(b_i * s + b_j * (t - s))) =
          Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hfac, MeasureTheory.integral_const_mul]
    congr 1
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s ∪ Set.Ioi s := (Set.Ioc_union_Ioi_eq_Ioi hs).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) s) (Set.Ioi s) := Set.Ioc_disjoint_Ioi_same
    have hadd := MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hf_int0.mono_set (Set.Ioc_subset_Ioi_self))
      (hf_int0.mono_set (Set.Ioi_subset_Ioi hs))
    rw [← hunion, ← intervalIntegral.integral_of_le hs] at hadd
    linarith
  have hcont_outer : ContinuousOn
      (fun s => ∫ t in Set.Ioi s, Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t)
      (Set.Ioi (0 : ℝ)) := by
    have hcont_rhs : Continuous (fun s => A s * Real.exp (-(b_i - b_j) * s) *
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp ((-b_j) * t) * B t) -
          ∫ t in (0 : ℝ)..s, Real.exp ((-b_j) * t) * B t)) := by
      have hprim : Continuous (fun s => ∫ t in (0 : ℝ)..s, Real.exp ((-b_j) * t) * B t) :=
        intervalIntegral.continuous_primitive (fun a b => (by fun_prop : Continuous _).intervalIntegrable a b) 0
      fun_prop
    exact hcont_rhs.continuousOn.congr fun s hs => hsplit_s s (le_of_lt hs)
  have hdom : MeasureTheory.IntegrableOn (fun s : ℝ => (MA * MB / b_j) * Real.exp ((-b_i) * s)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -b_i < 0) 0).const_mul _
  refine hdom.mono' (hcont_outer.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  have hint_s := t09_bilinear_inner_integrable (b_i := b_i) (A := A) hbj hB_cont ⟨MB, hMB⟩ s hs0
  have hmaj_s : MeasureTheory.IntegrableOn
      (fun t => (MA * MB * Real.exp (-(b_i - b_j) * s)) * Real.exp ((-b_j) * t)) (Set.Ioi s) :=
    (integrableOn_exp_mul_Ioi (by linarith : -b_j < 0) s).const_mul _
  calc ‖∫ t in Set.Ioi s, Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t‖
      ≤ ∫ t in Set.Ioi s, ‖Real.exp (-(b_i * s + b_j * (t - s))) * A s * B t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi s, (MA * MB * Real.exp (-(b_i - b_j) * s)) * Real.exp ((-b_j) * t) := by
        refine MeasureTheory.setIntegral_mono_on hint_s.norm hmaj_s measurableSet_Ioi fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(b_i * s + b_j * (t - s))) =
            Real.exp (-(b_i - b_j) * s) * Real.exp ((-b_j) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        have hAB : |A s| * |B t| ≤ MA * MB :=
          mul_le_mul (hMA s hs0) (hMB t (le_trans hs0 (le_of_lt ht))) (abs_nonneg _) hMA_nn
        have hmul := mul_le_mul_of_nonneg_left hAB
          (mul_nonneg (Real.exp_nonneg (-(b_i - b_j) * s)) (Real.exp_nonneg ((-b_j) * t)))
        linarith
    _ = (MA * MB / b_j) * Real.exp ((-b_i) * s) := by
        rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith : -b_j < 0) s]
        have hexp : Real.exp (-(b_i - b_j) * s) * Real.exp (-b_j * s) = Real.exp ((-b_i) * s) := by
          rw [← Real.exp_add]; congr 1; ring
        have hbj_ne : b_j ≠ 0 := ne_of_gt hbj
        calc MA * MB * Real.exp (-(b_i - b_j) * s) * (-Real.exp (-b_j * s) / -b_j)
            = (MA * MB / b_j) * (Real.exp (-(b_i - b_j) * s) * Real.exp (-b_j * s)) := by
              field_simp [hbj_ne]
          _ = (MA * MB / b_j) * Real.exp ((-b_i) * s) := by rw [hexp]

private lemma t09_cross_left_zero {i j : ℕ} (hj : 2 ≤ j) (hji : j ≤ i)
    {G : ℝ → ℝ} {s₁ s₂ η : ℝ} (_hs1 : 0 < s₁) (hs12 : s₁ < s₂)
    (hG_cont : Continuous G) (hG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0)
    (hG_Z : ∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z) :
    ∫ s in Set.Ioi (0 : ℝ),
      ∫ t in Set.Ioi s,
        Real.exp (-(coalRate i * s + coalRate j * (t - s))) * G s * (1 + η * Real.exp (-(2 * t))) = 0 := by
  have hbi : 0 < coalRate i := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one (le_trans hj hji))
  have hbj : 0 < coalRate j := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one hj)
  have hinner : ∀ s : ℝ,
      (∫ t in Set.Ioi s,
          Real.exp (-(coalRate i * s + coalRate j * (t - s))) * G s * (1 + η * Real.exp (-(2 * t)))) =
        (1 / coalRate j) * (Real.exp (-(coalRate i * s)) * G s) +
        (η / (coalRate j + 2)) * (Real.exp (-((coalRate i + 2) * s)) * G s) := by
    intro s
    have hsplit : (fun t => Real.exp (-(coalRate i * s + coalRate j * (t - s))) * G s * (1 + η * Real.exp (-(2 * t)))) =
        fun t => (Real.exp (-(coalRate i - coalRate j) * s) * G s) * Real.exp ((-coalRate j) * t) +
          (η * Real.exp (-(coalRate i - coalRate j) * s) * G s) * Real.exp ((-(coalRate j + 2)) * t) := by
      funext t
      have h1 : Real.exp (-(coalRate i * s + coalRate j * (t - s))) =
          Real.exp (-(coalRate i - coalRate j) * s) * Real.exp ((-coalRate j) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp ((-coalRate j) * t) * Real.exp (-(2 * t)) =
          Real.exp ((-(coalRate j + 2)) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(coalRate i * s + coalRate j * (t - s))) * G s * (1 + η * Real.exp (-(2 * t)))
          = Real.exp (-(coalRate i - coalRate j) * s) * Real.exp ((-coalRate j) * t) * G s *
              (1 + η * Real.exp (-(2 * t))) := by rw [h1]
        _ = (Real.exp (-(coalRate i - coalRate j) * s) * G s) * Real.exp ((-coalRate j) * t) +
            (η * Real.exp (-(coalRate i - coalRate j) * s) * G s) *
              (Real.exp ((-coalRate j) * t) * Real.exp (-(2 * t))) := by ring
        _ = _ := by rw [h2]
    rw [hsplit]
    have hi1 : MeasureTheory.IntegrableOn
        (fun t => (Real.exp (-(coalRate i - coalRate j) * s) * G s) * Real.exp ((-coalRate j) * t)) (Set.Ioi s) :=
      (integrableOn_exp_mul_Ioi (by linarith) s).const_mul _
    have hi2 : MeasureTheory.IntegrableOn
        (fun t => (η * Real.exp (-(coalRate i - coalRate j) * s) * G s) * Real.exp ((-(coalRate j + 2)) * t)) (Set.Ioi s) :=
      (integrableOn_exp_mul_Ioi (by linarith) s).const_mul _
    rw [MeasureTheory.integral_add hi1 hi2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (by linarith) s, integral_exp_mul_Ioi (by linarith) s]
    have he1 : Real.exp (-(coalRate i - coalRate j) * s) * Real.exp (-coalRate j * s) =
        Real.exp (-(coalRate i * s)) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (-(coalRate i - coalRate j) * s) * Real.exp (-(coalRate j + 2) * s) =
        Real.exp (-((coalRate i + 2) * s)) := by rw [← Real.exp_add]; congr 1; ring
    have hbj_ne : coalRate j ≠ 0 := ne_of_gt hbj
    have hbj2_ne : coalRate j + 2 ≠ 0 := by linarith
    have ht1 : Real.exp (-(coalRate i - coalRate j) * s) * G s * (-Real.exp (-coalRate j * s) / -coalRate j) =
        (1 / coalRate j) * (Real.exp (-(coalRate i * s)) * G s) := by
      rw [← he1]; field_simp [hbj_ne]
    have ht2 : η * Real.exp (-(coalRate i - coalRate j) * s) * G s *
        (-Real.exp (-(coalRate j + 2) * s) / -(coalRate j + 2)) =
        (η / (coalRate j + 2)) * (Real.exp (-((coalRate i + 2) * s)) * G s) := by
      rw [← he2]; field_simp [hbj2_ne]
    linarith
  simp_rw [hinner]
  have hG_bd : ∃ M : ℝ, ∀ s : ℝ, |G s| ≤ M := by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hs12)) hG_cont.abs.continuousOn
    refine ⟨|G s₀|, fun s => ?_⟩
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · exact hs₀ hs
    · rw [hG_supp s hs, abs_zero]; exact abs_nonneg _
  obtain ⟨MG, hMG⟩ := hG_bd
  have hMG_nn : 0 ≤ MG := le_trans (abs_nonneg (G 0)) (hMG 0)
  have hint_lap : ∀ z : ℝ, 0 < z → MeasureTheory.IntegrableOn (fun s => Real.exp (-(z * s)) * G s) (Set.Ioi (0 : ℝ)) := by
    intro z hz
    have hdom := (integrableOn_exp_mul_Ioi (by linarith : -z < 0) 0).const_mul MG
    refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(z * s) = (-z) * s by ring]
    calc Real.exp ((-z) * s) * |G s| ≤ Real.exp ((-z) * s) * MG :=
          mul_le_mul_of_nonneg_left (hMG s) (Real.exp_nonneg _)
      _ = MG * Real.exp ((-z) * s) := mul_comm _ _
  rw [MeasureTheory.integral_add ((hint_lap _ hbi).const_mul _) ((hint_lap _ (by linarith)).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hz1 : laplaceReal G (coalRate i) = 0 := (hG_Z _ ⟨i, le_trans hj hji, Or.inl rfl⟩).1
  have hz2 : laplaceReal G (coalRate i + 2) = 0 := (hG_Z _ ⟨i, le_trans hj hji, Or.inr rfl⟩).1
  unfold laplaceReal at hz1 hz2
  rw [hz1, hz2]; ring

private lemma t09_cross_right_zero {i j : ℕ} (hj : 2 ≤ j) (hji : j ≤ i)
    {G : ℝ → ℝ} {s₁ s₂ η : ℝ} (hs1 : 0 < s₁) (hs12 : s₁ < s₂) (hη : 0 < η)
    (hG_cont : Continuous G) (hG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0)
    (hG_Z : ∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z) :
    ∫ s in Set.Ioi (0 : ℝ),
      ∫ t in Set.Ioi s,
        Real.exp (-(coalRate i * s + coalRate j * (t - s))) * (1 + η * Real.exp (-(2 * s))) * G t = 0 := by
  have hs2_pos : 0 < s₂ := lt_trans hs1 hs12
  have hbi : 0 < coalRate i := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one (le_trans hj hji))
  have hbj : 0 < coalRate j := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one hj)
  have hbij : coalRate j ≤ coalRate i := by
    unfold coalRate
    have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hji' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hji
    nlinarith
  let K : ℝ → ℝ → ℝ := fun s t =>
    Real.exp (-(coalRate i * s + coalRate j * (t - s))) * (1 + η * Real.exp (-(2 * s))) * G t
  let H : ℝ → ℝ → ℝ := fun s t => if s < t then K s t else 0
  have houter_eq : (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s, K s t) =
      ∫ s in Set.Ioc (0 : ℝ) s₂, ∫ t in Set.Ioc (0 : ℝ) s₂, H s t := by
    have hinner_eq : ∀ s ∈ Set.Ioc (0 : ℝ) s₂,
        (∫ t in Set.Ioi s, K s t) = ∫ t in Set.Ioc (0 : ℝ) s₂, H s t := by
      intro s hs
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases hst : s < t
      · by_cases ht2 : t ≤ s₂
        · have ht_ioc : t ∈ Set.Ioc (0 : ℝ) s₂ := ⟨lt_trans hs.1 hst, ht2⟩
          rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hst), Set.indicator_of_mem ht_ioc]
          simp only [H, hst, ↓reduceIte]
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hst), Set.indicator_of_notMem (fun hm => ht2 hm.2)]
          dsimp only [K]
          rw [hG_supp t (fun hm => ht2 hm.2), mul_zero]
      · rw [Set.indicator_of_notMem (fun hm => hst (Set.mem_Ioi.mp hm))]
        by_cases ht_ioc : t ∈ Set.Ioc (0 : ℝ) s₂
        · rw [Set.indicator_of_mem ht_ioc]
          simp only [H, hst, ↓reduceIte]
        · rw [Set.indicator_of_notMem ht_ioc]
    have houter_zero : ∀ s : ℝ, s₂ < s → (∫ t in Set.Ioi s, K s t) = 0 := by
      intro s hs
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      dsimp only [K]
      rw [hG_supp t (fun hm => by linarith [hm.2, Set.mem_Ioi.mp ht]), mul_zero]
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 s₂ ∪ Set.Ioi s₂ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hs2_pos)).symm
    have hG_bd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |G t| ≤ M := by
      obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hs12)) hG_cont.abs.continuousOn
      refine ⟨|G t₀|, fun t _ => ?_⟩
      by_cases ht : t ∈ Set.Icc s₁ s₂
      · exact ht₀ ht
      · rw [hG_supp t ht, abs_zero]; exact abs_nonneg _
    have hF0_bd : ∃ M : ℝ, ∀ s : ℝ, 0 ≤ s → |1 + η * Real.exp (-(2 * s))| ≤ M := by
      refine ⟨1 + η, fun s hs => ?_⟩
      rw [abs_of_pos (by positivity)]
      have : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hint_all := t09_bilinear_outer_integrable hbi hbj (by fun_prop) hG_cont hF0_bd hG_bd
    rw [hunion, MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self) (hint_all.mono_set (Set.Ioi_subset_Ioi (le_of_lt hs2_pos)))]
    have htail0 : ∫ s in Set.Ioi s₂, ∫ t in Set.Ioi s, K s t = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs => houter_zero s hs
    rw [htail0, add_zero]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_eq
  rw [houter_eq]
  have hH_int : MeasureTheory.Integrable (Function.uncurry H)
      ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂))) := by
    have hK_cont : Continuous (Function.uncurry K) := by
      unfold Function.uncurry K
      fun_prop
    have hmeas : MeasureTheory.AEStronglyMeasurable (Function.uncurry H)
        ((MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂)).prod
          (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) s₂))) := by
      have hopen : IsOpen {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd
      have hfun : Function.uncurry H = Set.indicator {p : ℝ × ℝ | p.1 < p.2} (Function.uncurry K) := by
        ext ⟨s, t⟩
        simp only [Function.uncurry, H, Set.indicator, Set.mem_ofPred_eq]
      rw [hfun]
      exact (hK_cont.aestronglyMeasurable.indicator hopen.measurableSet)
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((Set.nonempty_Icc.mpr (le_of_lt hs2_pos)).prod (Set.nonempty_Icc.mpr (le_of_lt hs2_pos)))
      (hK_cont.norm.continuousOn)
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
  have hinner_t : ∀ t ∈ Set.Ioc (0 : ℝ) s₂,
      (∫ s in Set.Ioc (0 : ℝ) s₂, H s t) =
        G t * Real.exp (-(coalRate j * t)) *
          ∫ s in (0 : ℝ)..t, Real.exp (-((coalRate i - coalRate j) * s)) * (1 + η * Real.exp (-(2 * s))) := by
    intro t ht
    have hrew : (∫ s in Set.Ioc (0 : ℝ) s₂, H s t) = ∫ s in (0 : ℝ)..t, K s t := by
      rw [intervalIntegral.integral_of_le (le_of_lt ht.1),
        ← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ ∂MeasureTheory.volume, s ≠ t := by
        rw [MeasureTheory.ae_iff]; simp only [not_not]; exact MeasureTheory.measure_singleton t
      filter_upwards [hne] with s hs
      by_cases hmem : s ∈ Set.Ioc (0 : ℝ) t
      · have hst : s < t := lt_of_le_of_ne hmem.2 hs
        have hmem2 : s ∈ Set.Ioc (0 : ℝ) s₂ := ⟨hmem.1, le_trans hmem.2 ht.2⟩
        rw [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem]
        simp only [H, hst, ↓reduceIte]
      · rw [Set.indicator_of_notMem hmem]
        by_cases hmem2 : s ∈ Set.Ioc (0 : ℝ) s₂
        · rw [Set.indicator_of_mem hmem2]
          have hnotlt : ¬ s < t := fun hlt => hmem ⟨hmem2.1, le_of_lt hlt⟩
          simp only [H, hnotlt, ↓reduceIte]
        · rw [Set.indicator_of_notMem hmem2]
    rw [hrew]
    have hfac : (fun s => K s t) = fun s =>
        (G t * Real.exp (-(coalRate j * t))) *
          (Real.exp (-((coalRate i - coalRate j) * s)) * (1 + η * Real.exp (-(2 * s)))) := by
      funext s
      dsimp only [K]
      have hexp : Real.exp (-(coalRate i * s + coalRate j * (t - s))) =
          Real.exp (-(coalRate j * t)) * Real.exp (-((coalRate i - coalRate j) * s)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hfac, intervalIntegral.integral_const_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hinner_t]
  have hint_exp : ∀ (c t : ℝ), c ≠ 0 →
      ∫ s in (0 : ℝ)..t, Real.exp (-(c * s)) = (1 - Real.exp (-(c * t))) / c := by
    intro c t hc
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x => -Real.exp (-(c * x)) / c) (Real.exp (-(c * s))) s := by
      intro s
      have hlin : HasDerivAt (fun x => -(c * x)) (-c) s := by
        convert ((hasDerivAt_id' s).const_mul c).fun_neg using 1; ring
      have h1 := (hlin.exp.fun_neg).div_const c
      convert h1 using 1
      field_simp [hc]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      ((by fun_prop : Continuous _).intervalIntegrable 0 t)]
    simp only [mul_zero, neg_zero, Real.exp_zero]
    field_simp [hc]; ring
  have hIoc_to_Ioi : ∀ f : ℝ → ℝ, (∀ t, t ∉ Set.Icc s₁ s₂ → f t = 0) →
      ∫ t in Set.Ioc (0 : ℝ) s₂, f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    intro f hf
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    by_cases hm : t ∈ Set.Icc s₁ s₂
    · have h1 : t ∈ Set.Ioc (0 : ℝ) s₂ := ⟨lt_of_lt_of_le hs1 hm.1, hm.2⟩
      have h2 : t ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hs1 hm.1
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have hf0 := hf t hm
      by_cases h1 : t ∈ Set.Ioc (0 : ℝ) s₂
      · rw [Set.indicator_of_mem h1, hf0]
        by_cases h2 : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h2, hf0]
        · rw [Set.indicator_of_notMem h2]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : t ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem h2, hf0]
        · rw [Set.indicator_of_notMem h2]
  have hG_lap_int : ∀ z : ℝ, MeasureTheory.IntegrableOn (fun t => Real.exp (-(z * t)) * G t) (Set.Ioc (0 : ℝ) s₂) :=
    fun z => ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  by_cases heq_ij : i = j
  · subst heq_ij
    have hval : ∀ t ∈ Set.Ioc (0 : ℝ) s₂,
        G t * Real.exp (-(coalRate i * t)) *
          (∫ s in (0 : ℝ)..t, Real.exp (-((coalRate i - coalRate i) * s)) * (1 + η * Real.exp (-(2 * s)))) =
          (t * Real.exp (-(coalRate i * t)) * G t) +
            (η / 2) * (Real.exp (-(coalRate i * t)) * G t) -
            (η / 2) * (Real.exp (-((coalRate i + 2) * t)) * G t) := by
      intro t _
      have hrew : (fun s => Real.exp (-((coalRate i - coalRate i) * s)) * (1 + η * Real.exp (-(2 * s)))) =
          fun s => (1 : ℝ) + η * Real.exp (-(2 * s)) := by
        funext s; simp
      rw [hrew, intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous _).intervalIntegrable 0 t),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        hint_exp 2 t (by norm_num)]
      simp only [sub_zero, smul_eq_mul, mul_one]
      have hexp : Real.exp (-(coalRate i * t)) * Real.exp (-(2 * t)) =
          Real.exp (-((coalRate i + 2) * t)) := by rw [← Real.exp_add]; congr 1; ring
      calc G t * Real.exp (-(coalRate i * t)) * (t + η * ((1 - Real.exp (-(2 * t))) / 2))
          = t * Real.exp (-(coalRate i * t)) * G t +
            (η / 2) * (Real.exp (-(coalRate i * t)) * G t) -
            (η / 2) * ((Real.exp (-(coalRate i * t)) * Real.exp (-(2 * t))) * G t) := by ring
        _ = _ := by rw [hexp]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hval]
    have ht_int : MeasureTheory.IntegrableOn (fun t => t * Real.exp (-(coalRate i * t)) * G t) (Set.Ioc (0 : ℝ) s₂) :=
      ((by fun_prop : Continuous _).continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hadd_int : MeasureTheory.IntegrableOn
        (fun t => t * Real.exp (-(coalRate i * t)) * G t + (η / 2) * (Real.exp (-(coalRate i * t)) * G t))
        (Set.Ioc (0 : ℝ) s₂) := ht_int.add ((hG_lap_int _).const_mul _)
    rw [MeasureTheory.integral_sub hadd_int ((hG_lap_int _).const_mul _),
      MeasureTheory.integral_add ht_int ((hG_lap_int _).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero]),
      hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero]),
      hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero])]
    have hz1 := hG_Z (coalRate i) ⟨i, hj, Or.inl rfl⟩
    have hz2 := (hG_Z (coalRate i + 2) ⟨i, hj, Or.inr rfl⟩).1
    have hd1 := t09_laplaceReal_hasDerivAt (coalRate i) hs1 hs12 hG_cont hG_supp
    have hdt0 : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(coalRate i * t)) * G t = 0 := by
      have := hd1.unique hz1.2; linarith
    have hl1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(coalRate i * t)) * G t = 0 := hz1.1
    have hl2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((coalRate i + 2) * t)) * G t = 0 := hz2
    rw [hdt0, hl1, hl2]; ring
  · have hlt_ij : j < i := lt_of_le_of_ne hji (Ne.symm heq_ij)
    have hdiff_pos : 0 < coalRate i - coalRate j := by
      unfold coalRate
      have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hlt' : (j : ℝ) < (i : ℝ) := by exact_mod_cast hlt_ij
      nlinarith
    set c₁ : ℝ := coalRate i - coalRate j
    set c₂ : ℝ := coalRate i - coalRate j + 2
    have hc₁_ne : c₁ ≠ 0 := ne_of_gt hdiff_pos
    have hc₂_ne : c₂ ≠ 0 := by dsimp only [c₂]; linarith
    have hval : ∀ t ∈ Set.Ioc (0 : ℝ) s₂,
        G t * Real.exp (-(coalRate j * t)) *
          (∫ s in (0 : ℝ)..t, Real.exp (-((coalRate i - coalRate j) * s)) * (1 + η * Real.exp (-(2 * s)))) =
          ((1 / c₁) * (Real.exp (-(coalRate j * t)) * G t) -
            (1 / c₁) * (Real.exp (-(coalRate i * t)) * G t)) +
          ((η / c₂) * (Real.exp (-(coalRate j * t)) * G t) -
            (η / c₂) * (Real.exp (-((coalRate i + 2) * t)) * G t)) := by
      intro t _
      have hrew : (fun s => Real.exp (-((coalRate i - coalRate j) * s)) * (1 + η * Real.exp (-(2 * s)))) =
          fun s => Real.exp (-(c₁ * s)) + η * Real.exp (-(c₂ * s)) := by
        funext s
        have hexp : Real.exp (-(c₁ * s)) * Real.exp (-(2 * s)) = Real.exp (-(c₂ * s)) := by
          rw [← Real.exp_add]; congr 1; dsimp only [c₁, c₂]; ring
        calc Real.exp (-((coalRate i - coalRate j) * s)) * (1 + η * Real.exp (-(2 * s)))
            = Real.exp (-(c₁ * s)) + η * (Real.exp (-(c₁ * s)) * Real.exp (-(2 * s))) := by
              dsimp only [c₁]; ring
          _ = Real.exp (-(c₁ * s)) + η * Real.exp (-(c₂ * s)) := by rw [hexp]
      rw [hrew, intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 t)
        ((by fun_prop : Continuous _).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul,
        hint_exp c₁ t hc₁_ne, hint_exp c₂ t hc₂_ne]
      have he1 : Real.exp (-(coalRate j * t)) * Real.exp (-(c₁ * t)) = Real.exp (-(coalRate i * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₁]; ring
      have he2 : Real.exp (-(coalRate j * t)) * Real.exp (-(c₂ * t)) = Real.exp (-((coalRate i + 2) * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₂]; ring
      calc G t * Real.exp (-(coalRate j * t)) *
            ((1 - Real.exp (-(c₁ * t))) / c₁ + η * ((1 - Real.exp (-(c₂ * t))) / c₂))
          = ((1 / c₁) * (Real.exp (-(coalRate j * t)) * G t) -
              (1 / c₁) * ((Real.exp (-(coalRate j * t)) * Real.exp (-(c₁ * t))) * G t)) +
            ((η / c₂) * (Real.exp (-(coalRate j * t)) * G t) -
              (η / c₂) * ((Real.exp (-(coalRate j * t)) * Real.exp (-(c₂ * t))) * G t)) := by
            field_simp [hc₁_ne, hc₂_ne]
        _ = _ := by rw [he1, he2]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hval]
    have h1 : MeasureTheory.IntegrableOn
        (fun t => (1 / c₁) * (Real.exp (-(coalRate j * t)) * G t) -
          (1 / c₁) * (Real.exp (-(coalRate i * t)) * G t)) (Set.Ioc (0 : ℝ) s₂) :=
      ((hG_lap_int (coalRate j)).const_mul (1 / c₁)).sub ((hG_lap_int (coalRate i)).const_mul (1 / c₁))
    have h2 : MeasureTheory.IntegrableOn
        (fun t => (η / c₂) * (Real.exp (-(coalRate j * t)) * G t) -
          (η / c₂) * (Real.exp (-((coalRate i + 2) * t)) * G t)) (Set.Ioc (0 : ℝ) s₂) :=
      ((hG_lap_int (coalRate j)).const_mul (η / c₂)).sub ((hG_lap_int (coalRate i + 2)).const_mul (η / c₂))
    rw [MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_sub ((hG_lap_int _).const_mul _) ((hG_lap_int _).const_mul _),
      MeasureTheory.integral_sub ((hG_lap_int _).const_mul _) ((hG_lap_int _).const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rw [hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero]),
      hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero]),
      hIoc_to_Ioi _ (fun t ht => by rw [hG_supp t ht, mul_zero])]
    have hzj : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(coalRate j * t)) * G t = 0 :=
      (hG_Z (coalRate j) ⟨j, hj, Or.inl rfl⟩).1
    have hzi : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(coalRate i * t)) * G t = 0 :=
      (hG_Z (coalRate i) ⟨i, le_trans hj hji, Or.inl rfl⟩).1
    have hzi2 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((coalRate i + 2) * t)) * G t = 0 :=
      (hG_Z (coalRate i + 2) ⟨i, le_trans hj hji, Or.inr rfl⟩).1
    rw [hzj, hzi, hzi2]; ring

/-- Target 09 (§6 steps 1–2, Theorem 1.5 parts 1 & 2): Gap `2 ∉ 𝒵 = {b_j, b_j + 2 : j ≥ 2}`,
explicit construction of a nonzero smooth compactly supported perturbation `G ∈ C_c^∞((0, ∞))`
with simple zero at `0`, double zeros throughout `𝒵`, and `L[G](2) > 0`, and exact agreement
of all single-locus first moments `L[F](b_j)` and all ordered second moments `I_{i,j}[F]`
(`i ≥ j ≥ 2`) for smooth strictly monotone histories `F_±(s) = 1 + η e^{-2s} ± ε G(s)`. -/
theorem t09_single_locus_all_n_moment_invariance :
    (∀ j : ℕ, 2 ≤ j → coalRate j ≠ 2 ∧ coalRate j + 2 ≠ 2) ∧
    (∃ (G : ℝ → ℝ) (s₁ s₂ : ℝ),
      0 < s₁ ∧ s₁ < s₂ ∧
      ContDiff ℝ (⊤ : ℕ∞) G ∧
      (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) ∧
      laplaceReal G 0 = 0 ∧
      0 < laplaceReal G 2 ∧
      (∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z)) ∧
    (∀ (G : ℝ → ℝ) (s₁ s₂ η : ℝ),
      0 < s₁ → s₁ < s₂ → 0 < η →
      ContDiff ℝ (⊤ : ℕ∞) G →
      (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → G s = 0) →
      laplaceReal G 0 = 0 →
      (∀ z ∈ Zset, laplaceReal G z = 0 ∧ HasDerivAt (laplaceReal G) 0 z) →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : ℝ, 0 < ε → ε < ε₀ →
          let Fpos : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s
          let Fneg : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s
          ContDiff ℝ (⊤ : ℕ∞) Fpos ∧ ContDiff ℝ (⊤ : ℕ∞) Fneg ∧
          StrictAntiOn Fpos (Set.Ici 0) ∧ StrictAntiOn Fneg (Set.Ici 0) ∧
          (∃ lo hi : ℝ, IsBoundedPos Fpos lo hi ∧ IsBoundedPos Fneg lo hi) ∧
          (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → Fpos s = Fneg s) ∧
          (∀ s : ℝ, s ∉ Set.Ioo s₁ s₂ →
            ∫ u in (0 : ℝ)..s, Fpos u = ∫ u in (0 : ℝ)..s, Fneg u) ∧
          (∀ j : ℕ, 2 ≤ j → laplaceReal Fpos (coalRate j) = laplaceReal Fneg (coalRate j)) ∧
          (∀ i j : ℕ, 2 ≤ j → j ≤ i →
            singleLocusBilinear i j Fpos = singleLocusBilinear i j Fneg)) := by
  refine ⟨t09_gap_two, t09_exists_perturbation, ?_⟩
  intro G s₁ s₂ η hs1 hs12 hη hG_sm hG_supp hG_lap0 hG_Z
  have hG_cont : Continuous G := hG_sm.continuous
  have hdG_cont : Continuous (deriv G) := hG_sm.continuous_deriv (by simp)
  have hdG_supp : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → deriv G s = 0 := by
    intro s hs
    have hev : G =ᶠ[nhds s] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_Icc.isOpen_compl).mem_nhds hs] with y hy
      exact hG_supp y hy
    rw [hev.deriv_eq, deriv_const]
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hs12)) hG_cont.abs.continuousOn
  obtain ⟨u₁, _, hu₁⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (le_of_lt hs12)) hdG_cont.abs.continuousOn
  set M₀ : ℝ := |G u₀| + 1
  set M₁ : ℝ := |deriv G u₁| + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₁_pos : 0 < M₁ := by positivity
  have hG_bd : ∀ s : ℝ, |G s| ≤ M₀ := fun s => by
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · have hmax : |G s| ≤ |G u₀| := hu₀ hs
      dsimp only [M₀]; linarith
    · rw [hG_supp s hs, abs_zero]; linarith
  have hdG_bd : ∀ s : ℝ, |deriv G s| ≤ M₁ := fun s => by
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · have hmax : |deriv G s| ≤ |deriv G u₁| := hu₁ hs
      dsimp only [M₁]; linarith
    · rw [hdG_supp s hs, abs_zero]; linarith
  set ε₀ : ℝ := min (1 / (2 * M₀)) (η * Real.exp (-(2 * s₂)) / M₁)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_lt => ?_⟩
  dsimp only
  let F₀ : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s))
  let Fpos : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) + ε * G s
  let Fneg : ℝ → ℝ := fun s => 1 + η * Real.exp (-(2 * s)) - ε * G s
  have hF₀_sm : ContDiff ℝ (⊤ : ℕ∞) F₀ := by
    refine contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp ?_))
    exact (contDiff_const.mul contDiff_id).neg
  have hFpos_sm : ContDiff ℝ (⊤ : ℕ∞) Fpos := hF₀_sm.add (contDiff_const.mul hG_sm)
  have hFneg_sm : ContDiff ℝ (⊤ : ℕ∞) Fneg := hF₀_sm.sub (contDiff_const.mul hG_sm)
  have hF₀_deriv : ∀ s : ℝ, HasDerivAt F₀ (-2 * η * Real.exp (-(2 * s))) s := fun s => by
    have hlin : HasDerivAt (fun x => -(2 * x)) (-2) s := by
      convert ((hasDerivAt_id' s).const_mul (2 : ℝ)).fun_neg using 1; ring
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_add (hlin.exp.const_mul η)
    convert h1 using 1; ring
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (deriv G s) s :=
    fun s => (hG_sm.differentiable (by simp) s).hasDerivAt
  have hFpos_anti : StrictAntiOn Fpos (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hFpos_sm.continuous.continuousOn ?_
    intro s _
    have hd : HasDerivAt Fpos (-2 * η * Real.exp (-(2 * s)) + ε * deriv G s) s :=
      (hF₀_deriv s).fun_add ((hG_deriv s).const_mul ε)
    rw [hd.deriv]
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · have hexp : Real.exp (-(2 * s₂)) ≤ Real.exp (-(2 * s)) := Real.exp_le_exp.mpr (by linarith [hs.2])
      have hηexp : η * Real.exp (-(2 * s₂)) ≤ η * Real.exp (-(2 * s)) := mul_le_mul_of_nonneg_left hexp (le_of_lt hη)
      have hε1 : ε < η * Real.exp (-(2 * s₂)) / M₁ := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have hεM : ε * M₁ < η * Real.exp (-(2 * s₂)) := (lt_div_iff₀ hM₁_pos).mp hε1
      have hdg : ε * deriv G s ≤ ε * M₁ := by
        calc ε * deriv G s ≤ ε * |deriv G s| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
          _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hdG_bd s) (le_of_lt hε)
      have hexp_pos : 0 < η * Real.exp (-(2 * s)) := by positivity
      linarith
    · rw [hdG_supp s hs, mul_zero, add_zero]
      have : 0 < η * Real.exp (-(2 * s)) := by positivity
      linarith
  have hFneg_anti : StrictAntiOn Fneg (Set.Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hFneg_sm.continuous.continuousOn ?_
    intro s _
    have hd : HasDerivAt Fneg (-2 * η * Real.exp (-(2 * s)) - ε * deriv G s) s :=
      (hF₀_deriv s).fun_sub ((hG_deriv s).const_mul ε)
    rw [hd.deriv]
    by_cases hs : s ∈ Set.Icc s₁ s₂
    · have hexp : Real.exp (-(2 * s₂)) ≤ Real.exp (-(2 * s)) := Real.exp_le_exp.mpr (by linarith [hs.2])
      have hηexp : η * Real.exp (-(2 * s₂)) ≤ η * Real.exp (-(2 * s)) := mul_le_mul_of_nonneg_left hexp (le_of_lt hη)
      have hε1 : ε < η * Real.exp (-(2 * s₂)) / M₁ := lt_of_lt_of_le hε_lt (min_le_right _ _)
      have hεM : ε * M₁ < η * Real.exp (-(2 * s₂)) := (lt_div_iff₀ hM₁_pos).mp hε1
      have hdg : -(ε * deriv G s) ≤ ε * M₁ := by
        calc -(ε * deriv G s) = ε * (-deriv G s) := by ring
          _ ≤ ε * |deriv G s| := mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt hε)
          _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hdG_bd s) (le_of_lt hε)
      have hexp_pos : 0 < η * Real.exp (-(2 * s)) := by positivity
      linarith
    · rw [hdG_supp s hs, mul_zero, sub_zero]
      have : 0 < η * Real.exp (-(2 * s)) := by positivity
      linarith
  have hbd_pos : ∃ lo hi : ℝ, IsBoundedPos Fpos lo hi ∧ IsBoundedPos Fneg lo hi := by
    refine ⟨1 / 2, 2 + η, ⟨by norm_num, by linarith, fun s hs => ?_⟩, ⟨by norm_num, by linarith, fun s hs => ?_⟩⟩
    · have hεM : ε * |G s| ≤ 1 / 2 := by
        have h1 : ε ≤ 1 / (2 * M₀) := le_trans (le_of_lt hε_lt) (min_le_left _ _)
        have h2 : ε * M₀ ≤ 1 / 2 := by
          calc ε * M₀ ≤ (1 / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right h1 (le_of_lt hM₀_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hM₀_pos]
        exact le_trans (mul_le_mul_of_nonneg_left (hG_bd s) (le_of_lt hε)) h2
      have habs := abs_le.mp (show |ε * G s| ≤ 1 / 2 by rwa [abs_mul, abs_of_pos hε])
      have hexp_pos : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
      have hexp_le : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp only [Fpos]; constructor <;> nlinarith
    · have hεM : ε * |G s| ≤ 1 / 2 := by
        have h1 : ε ≤ 1 / (2 * M₀) := le_trans (le_of_lt hε_lt) (min_le_left _ _)
        have h2 : ε * M₀ ≤ 1 / 2 := by
          calc ε * M₀ ≤ (1 / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right h1 (le_of_lt hM₀_pos)
            _ = 1 / 2 := by field_simp [ne_of_gt hM₀_pos]
        exact le_trans (mul_le_mul_of_nonneg_left (hG_bd s) (le_of_lt hε)) h2
      have habs := abs_le.mp (show |ε * G s| ≤ 1 / 2 by rwa [abs_mul, abs_of_pos hε])
      have hexp_pos : 0 < Real.exp (-(2 * s)) := Real.exp_pos _
      have hexp_le : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      dsimp only [Fneg]; constructor <;> nlinarith
  have hagree : ∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → Fpos s = Fneg s := by
    intro s hs; dsimp only [Fpos, Fneg]; rw [hG_supp s hs]; ring
  have hint_eq : ∀ s : ℝ, s ∉ Set.Ioo s₁ s₂ →
      ∫ u in (0 : ℝ)..s, Fpos u = ∫ u in (0 : ℝ)..s, Fneg u := by
    intro s hs
    have hG_int0 : ∫ u in (0 : ℝ)..s, G u = 0 := by
      have hcases : s ≤ s₁ ∨ s₂ ≤ s := by
        by_contra h; push Not at h; exact hs ⟨h.1, h.2⟩
      rcases hcases with hle | hge
      · have hae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ∈ Set.uIoc (0 : ℝ) s → G u = 0 := by
          have hne : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ s₁ := by
            rw [MeasureTheory.ae_iff]; simp only [not_not]; exact MeasureTheory.measure_singleton s₁
          filter_upwards [hne] with u hu hmem
          apply hG_supp u
          intro hicc
          rcases le_total 0 s with h0s | hs0
          · rw [Set.uIoc_of_le h0s] at hmem
            exact hu (le_antisymm (le_trans hmem.2 hle) hicc.1)
          · rw [Set.uIoc_of_ge hs0] at hmem
            linarith [hmem.2, hicc.1]
        rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
      · rw [intervalIntegral.integral_of_le (le_trans (le_of_lt hs1) (le_trans (le_of_lt hs12) hge))]
        have heq_Ioi : ∫ u in Set.Ioc (0 : ℝ) s, G u = ∫ u in Set.Ioi (0 : ℝ), G u := by
          rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Ioi]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          by_cases hm : u ∈ Set.Icc s₁ s₂
          · have h1 : u ∈ Set.Ioc (0 : ℝ) s := ⟨lt_of_lt_of_le hs1 hm.1, le_trans hm.2 hge⟩
            have h2 : u ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le hs1 hm.1
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          · have h0 := hG_supp u hm
            by_cases h1 : u ∈ Set.Ioc (0 : ℝ) s
            · rw [Set.indicator_of_mem h1, h0]
              by_cases h2 : u ∈ Set.Ioi (0 : ℝ)
              · rw [Set.indicator_of_mem h2, h0]
              · rw [Set.indicator_of_notMem h2]
            · rw [Set.indicator_of_notMem h1]
              by_cases h2 : u ∈ Set.Ioi (0 : ℝ)
              · rw [Set.indicator_of_mem h2, h0]
              · rw [Set.indicator_of_notMem h2]
        rw [heq_Ioi]
        simpa [laplaceReal] using hG_lap0
    have hiF₀ : IntervalIntegrable F₀ MeasureTheory.volume 0 s := hF₀_sm.continuous.intervalIntegrable 0 s
    have hiG : IntervalIntegrable (fun u => ε * G u) MeasureTheory.volume 0 s :=
      (hG_cont.const_mul ε).intervalIntegrable 0 s
    change ∫ u in (0 : ℝ)..s, (F₀ u + ε * G u) = ∫ u in (0 : ℝ)..s, (F₀ u - ε * G u)
    rw [intervalIntegral.integral_add hiF₀ hiG, intervalIntegral.integral_sub hiF₀ hiG,
      intervalIntegral.integral_const_mul, hG_int0]
    ring
  have hlap_eq : ∀ j : ℕ, 2 ≤ j → laplaceReal Fpos (coalRate j) = laplaceReal Fneg (coalRate j) := by
    intro j hj
    have hbj : 0 < coalRate j := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one hj)
    have hF₀_int : MeasureTheory.IntegrableOn (fun s => Real.exp (-(coalRate j * s)) * F₀ s) (Set.Ioi (0 : ℝ)) := by
      have hdom := (integrableOn_exp_mul_Ioi (by linarith : -coalRate j < 0) 0).const_mul (1 + η)
      refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(coalRate j * s) = (-coalRate j) * s by ring]
      have h1 : |F₀ s| ≤ 1 + η := by
        dsimp only [F₀]; rw [abs_of_pos (by positivity)]
        have : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hs])
        nlinarith
      calc Real.exp ((-coalRate j) * s) * |F₀ s| ≤ Real.exp ((-coalRate j) * s) * (1 + η) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
        _ = (1 + η) * Real.exp ((-coalRate j) * s) := mul_comm _ _
    have hG_int : MeasureTheory.IntegrableOn (fun s => Real.exp (-(coalRate j * s)) * G s) (Set.Ioi (0 : ℝ)) := by
      have hdom := (integrableOn_exp_mul_Ioi (by linarith : -coalRate j < 0) 0).const_mul M₀
      refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), show -(coalRate j * s) = (-coalRate j) * s by ring]
      calc Real.exp ((-coalRate j) * s) * |G s| ≤ Real.exp ((-coalRate j) * s) * M₀ :=
            mul_le_mul_of_nonneg_left (hG_bd s) (Real.exp_nonneg _)
        _ = M₀ * Real.exp ((-coalRate j) * s) := mul_comm _ _
    have hpos_rew : (fun s => Real.exp (-(coalRate j * s)) * Fpos s) =
        fun s => Real.exp (-(coalRate j * s)) * F₀ s + ε * (Real.exp (-(coalRate j * s)) * G s) := by
      funext s; dsimp only [Fpos, F₀]; ring
    have hneg_rew : (fun s => Real.exp (-(coalRate j * s)) * Fneg s) =
        fun s => Real.exp (-(coalRate j * s)) * F₀ s - ε * (Real.exp (-(coalRate j * s)) * G s) := by
      funext s; dsimp only [Fneg, F₀]; ring
    unfold laplaceReal
    rw [hpos_rew, hneg_rew, MeasureTheory.integral_add hF₀_int (hG_int.const_mul ε),
      MeasureTheory.integral_sub hF₀_int (hG_int.const_mul ε), MeasureTheory.integral_const_mul]
    have hz : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(coalRate j * s)) * G s = 0 :=
      (hG_Z (coalRate j) ⟨j, hj, Or.inl rfl⟩).1
    rw [hz]; ring
  have hbilin_eq : ∀ i j : ℕ, 2 ≤ j → j ≤ i →
      singleLocusBilinear i j Fpos = singleLocusBilinear i j Fneg := by
    intro i j hj hji
    have hbi : 0 < coalRate i := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one (le_trans hj hji))
    have hbj : 0 < coalRate j := lt_of_lt_of_le zero_lt_one (t09_coalRate_ge_one hj)
    have hF₀_bd : ∃ M : ℝ, ∀ s : ℝ, 0 ≤ s → |F₀ s| ≤ M := by
      refine ⟨1 + η, fun s hs => ?_⟩
      dsimp only [F₀]; rw [abs_of_pos (by positivity)]
      have : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have hG_bd' : ∃ M : ℝ, ∀ s : ℝ, 0 ≤ s → |G s| ≤ M := ⟨M₀, fun s _ => hG_bd s⟩
    let K : ℝ → ℝ → ℝ := fun s t => Real.exp (-(coalRate i * s + coalRate j * (t - s)))
    have hexpand : ∀ (σ : ℝ),
        singleLocusBilinear i j (fun s => F₀ s + σ * G s) =
          (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s, K s t * F₀ s * F₀ t) +
          σ * (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s, K s t * F₀ s * G t) +
          σ * (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s, K s t * G s * F₀ t) +
          σ ^ 2 * (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s, K s t * G s * G t) := by
      intro σ
      unfold singleLocusBilinear
      have hinner_exp : ∀ s ∈ Set.Ioi (0 : ℝ),
          (∫ t in Set.Ioi s, K s t * (F₀ s + σ * G s) * (F₀ t + σ * G t)) =
            (∫ t in Set.Ioi s, K s t * F₀ s * F₀ t) +
            σ * (∫ t in Set.Ioi s, K s t * F₀ s * G t) +
            σ * (∫ t in Set.Ioi s, K s t * G s * F₀ t) +
            σ ^ 2 * (∫ t in Set.Ioi s, K s t * G s * G t) := by
        intro s hs
        have hs0 : 0 ≤ s := le_of_lt hs
        have hi1 := t09_bilinear_inner_integrable (b_i := coalRate i) (b_j := coalRate j) hbj hF₀_sm.continuous hF₀_bd (A := F₀) s hs0
        have hi2 := t09_bilinear_inner_integrable (b_i := coalRate i) (b_j := coalRate j) hbj hG_cont hG_bd' (A := F₀) s hs0
        have hi3 := t09_bilinear_inner_integrable (b_i := coalRate i) (b_j := coalRate j) hbj hF₀_sm.continuous hF₀_bd (A := G) s hs0
        have hi4 := t09_bilinear_inner_integrable (b_i := coalRate i) (b_j := coalRate j) hbj hG_cont hG_bd' (A := G) s hs0
        have hrew : (fun t => K s t * (F₀ s + σ * G s) * (F₀ t + σ * G t)) =
            fun t => ((K s t * F₀ s * F₀ t + σ * (K s t * F₀ s * G t)) +
              σ * (K s t * G s * F₀ t)) + σ ^ 2 * (K s t * G s * G t) := by
          funext t; ring
        have hi12 : MeasureTheory.IntegrableOn
            (fun t => K s t * F₀ s * F₀ t + σ * (K s t * F₀ s * G t)) (Set.Ioi s) :=
          hi1.add (hi2.const_mul σ)
        have hi123 : MeasureTheory.IntegrableOn
            (fun t => (K s t * F₀ s * F₀ t + σ * (K s t * F₀ s * G t)) +
              σ * (K s t * G s * F₀ t)) (Set.Ioi s) :=
          hi12.add (hi3.const_mul σ)
        rw [hrew,
          MeasureTheory.integral_add hi123 (hi4.const_mul (σ ^ 2)),
          MeasureTheory.integral_add hi12 (hi3.const_mul σ),
          MeasureTheory.integral_add hi1 (hi2.const_mul σ),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner_exp]
      have ho1 := t09_bilinear_outer_integrable (b_i := coalRate i) (b_j := coalRate j) hbi hbj hF₀_sm.continuous hF₀_sm.continuous hF₀_bd hF₀_bd
      have ho2 := t09_bilinear_outer_integrable (b_i := coalRate i) (b_j := coalRate j) hbi hbj hF₀_sm.continuous hG_cont hF₀_bd hG_bd'
      have ho3 := t09_bilinear_outer_integrable (b_i := coalRate i) (b_j := coalRate j) hbi hbj hG_cont hF₀_sm.continuous hG_bd' hF₀_bd
      have ho4 := t09_bilinear_outer_integrable (b_i := coalRate i) (b_j := coalRate j) hbi hbj hG_cont hG_cont hG_bd' hG_bd'
      have ho12 : MeasureTheory.IntegrableOn
          (fun s => (∫ t in Set.Ioi s, K s t * F₀ s * F₀ t) +
            σ * ∫ t in Set.Ioi s, K s t * F₀ s * G t) (Set.Ioi (0 : ℝ)) :=
        ho1.add (ho2.const_mul σ)
      have ho123 : MeasureTheory.IntegrableOn
          (fun s => ((∫ t in Set.Ioi s, K s t * F₀ s * F₀ t) +
            σ * ∫ t in Set.Ioi s, K s t * F₀ s * G t) +
            σ * ∫ t in Set.Ioi s, K s t * G s * F₀ t) (Set.Ioi (0 : ℝ)) :=
        ho12.add (ho3.const_mul σ)
      rw [MeasureTheory.integral_add ho123 (ho4.const_mul (σ ^ 2)),
        MeasureTheory.integral_add ho12 (ho3.const_mul σ),
        MeasureTheory.integral_add ho1 (ho2.const_mul σ),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hpos_eq : Fpos = fun s => F₀ s + ε * G s := rfl
    have hneg_eq : Fneg = fun s => F₀ s + (-ε) * G s := by funext s; dsimp only [Fneg, F₀]; ring
    rw [hpos_eq, hneg_eq, hexpand ε, hexpand (-ε)]
    have hcr1 := t09_cross_right_zero hj hji hs1 hs12 hη hG_cont hG_supp hG_Z
    have hcr2 := t09_cross_left_zero (η := η) hj hji hs1 hs12 hG_cont hG_supp hG_Z
    dsimp only [K, F₀] at *
    rw [hcr1, hcr2]
    ring
  exact ⟨hFpos_sm, hFneg_sm, hFpos_anti, hFneg_anti, hbd_pos, hagree, hint_eq, hlap_eq, hbilin_eq⟩

end TwoLocusContrasts

