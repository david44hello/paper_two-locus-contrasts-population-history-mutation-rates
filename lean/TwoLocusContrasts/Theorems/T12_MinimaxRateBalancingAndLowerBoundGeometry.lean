-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private lemma pow_div_fact_le_exp (s : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ s / (s.factorial : ℝ) ≤ Real.exp x :=
  Real.pow_div_factorial_le_exp x hx s

private lemma exp_neg_mul_le_pow_neg (s : ℕ) (α x : ℝ) (hα : 0 < α) (hx : 0 < x) :
    Real.exp (-(α * x)) ≤ ((s.factorial : ℝ) / α ^ s) * x ^ (-(s : ℤ)) := by
  have h1 : (α * x) ^ s / (s.factorial : ℝ) ≤ Real.exp (α * x) :=
    pow_div_fact_le_exp s (α * x) (by positivity)
  have hfact : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hexp_pos : 0 < Real.exp (α * x) := Real.exp_pos _
  rw [Real.exp_neg, zpow_neg, zpow_natCast]
  rw [mul_pow] at h1
  rw [inv_eq_one_div, div_le_iff₀ hexp_pos]
  have h2 : (α ^ s * x ^ s) ≤ (s.factorial : ℝ) * Real.exp (α * x) := by
    rw [div_le_iff₀ hfact] at h1
    linarith
  have hax : 0 < α ^ s * x ^ s := by positivity
  calc (1 : ℝ) = (α ^ s * x ^ s) / (α ^ s * x ^ s) := (div_self (ne_of_gt hax)).symm
    _ ≤ ((s.factorial : ℝ) * Real.exp (α * x)) / (α ^ s * x ^ s) :=
        div_le_div_of_nonneg_right h2 (le_of_lt hax)
    _ = (s.factorial : ℝ) / α ^ s * (x ^ s)⁻¹ * Real.exp (α * x) := by
        field_simp [ne_of_gt hα, ne_of_gt hx]

private lemma minimax_upper_rate_balancing (s : ℕ) (C₁ C₂ C₃ C_K A : ℝ)
    (_hs : 1 ≤ s) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hCK : 0 < C_K) (hA : C₂ < A) :
    ∃ c₀ C_up M₀ ε₀ : ℝ, 0 < c₀ ∧ 0 < C_up ∧ 0 < M₀ ∧ 0 < ε₀ ∧
      ∀ (M : ℕ) (ε : ℝ), M₀ ≤ (M : ℝ) → ε ∈ Set.Ioo 0 ε₀ →
        let L : ℝ := Real.log (1 / ε)
        let n : ℕ := Nat.floor (c₀ * min (M : ℝ) (L / Real.log L))
        1 ≤ n ∧
        C₁ * (n : ℝ) ^ (-(s : ℤ)) +
          Real.exp (C₂ * n) *
            (C₃ * ε * Real.exp (C_K * n * Real.log n) + C₃ * Real.exp (-(A * n))) ≤
          C_up * minimaxRate s M ε := by
  let c₀ : ℝ := min (1 / (4 * C_K)) (min (1 / (4 * C₂)) 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_CK : c₀ ≤ 1 / (4 * C_K) := min_le_left _ _
  have hc₀_C2 : c₀ ≤ 1 / (4 * C₂) := (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_1 : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  let M₀ : ℝ := 2 / c₀
  have hM₀_pos : 0 < M₀ := by positivity
  let L₀ : ℝ := max (Real.exp 2) (4 / c₀ ^ 2)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  let ε₀ : ℝ := Real.exp (-L₀)
  have hε₀_pos : 0 < ε₀ := Real.exp_pos _
  let K_noise : ℝ := C₃ * ((s.factorial : ℝ) / (1 / 2 : ℝ) ^ s)
  let K_tail : ℝ := C₃ * ((s.factorial : ℝ) / (A - C₂) ^ s)
  let C_up : ℝ := (C₁ + K_tail) * (2 / c₀) ^ s + K_noise
  have hCup_pos : 0 < C_up := by
    have h1 : 0 < A - C₂ := sub_pos.mpr hA
    have hfact : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    positivity
  refine ⟨c₀, C_up, M₀, ε₀, hc₀_pos, hCup_pos, hM₀_pos, hε₀_pos, ?_⟩
  intro M ε hM hε L n
  have hL_gt : L₀ < L := by
    dsimp only [L]
    have h1 : Real.exp L₀ < 1 / ε := by
      rw [lt_div_iff₀ hε.1]
      have hlt : ε < Real.exp (-L₀) := hε.2
      calc Real.exp L₀ * ε < Real.exp L₀ * Real.exp (-L₀) :=
            mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 := Real.log_lt_log (Real.exp_pos L₀) h1
    rwa [Real.log_exp] at h2
  have hL_ge_e2 : Real.exp 2 ≤ L := (le_max_left _ _).trans (le_of_lt hL_gt)
  have hlogL_ge2 : 2 ≤ Real.log L := by
    have h1 := Real.log_le_log (Real.exp_pos 2) hL_ge_e2
    rwa [Real.log_exp] at h1
  have hL_pos : 0 < L := lt_trans hL₀_pos hL_gt
  have hlogL_pos : 0 < Real.log L := by linarith
  have hL_div_logL : 2 / c₀ ≤ L / Real.log L := by
    have hlog_le_sqrt : Real.log L ≤ Real.sqrt L := by
      have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L / 2 := by
        have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L / 2 by positivity)
        have h3 : Real.log (Real.sqrt L / 2) = Real.log (Real.sqrt L) - Real.log 2 :=
          Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hL_pos)) (by norm_num)
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      rw [Real.log_sqrt (le_of_lt hL_pos)] at h1
      linarith
    have hsqrt_ge : 2 / c₀ ≤ Real.sqrt L := by
      have h4 : 4 / c₀ ^ 2 ≤ L := (le_max_right _ _).trans (le_of_lt hL_gt)
      rw [Real.le_sqrt (by positivity) (le_of_lt hL_pos)]
      calc (2 / c₀) ^ 2 = 4 / c₀ ^ 2 := by ring
        _ ≤ L := h4
    rw [le_div_iff₀ hlogL_pos]
    calc (2 / c₀) * Real.log L ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul hsqrt_ge hlog_le_sqrt (le_of_lt hlogL_pos) (Real.sqrt_nonneg _)
      _ = L := Real.mul_self_sqrt (le_of_lt hL_pos)
  have hmin_ge : 2 / c₀ ≤ min (M : ℝ) (L / Real.log L) := le_min hM hL_div_logL
  have harg_ge2 : 2 ≤ c₀ * min (M : ℝ) (L / Real.log L) := by
    have h1 := mul_le_mul_of_nonneg_left hmin_ge (le_of_lt hc₀_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc₀_pos)] at h1
  have hn_ge1 : 1 ≤ n := by
    have : 2 ≤ n := Nat.le_floor harg_ge2
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_le : (n : ℝ) ≤ c₀ * min (M : ℝ) (L / Real.log L) :=
    Nat.floor_le (by linarith)
  have hn_ge_half : (c₀ / 2) * min (M : ℝ) (L / Real.log L) ≤ (n : ℝ) := by
    have hfl : c₀ * min (M : ℝ) (L / Real.log L) - 1 < (n : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hn_inv : (n : ℝ) ^ (-(s : ℤ)) ≤ (2 / c₀) ^ s * minimaxRate s M ε := by
    rw [zpow_neg, zpow_natCast]
    have hmin_pos : 0 < min (M : ℝ) (L / Real.log L) := lt_of_lt_of_le (by positivity) hmin_ge
    have hinv_le : (n : ℝ)⁻¹ ≤ (2 / c₀) * (min (M : ℝ) (L / Real.log L))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hn_pos]
      calc (1 : ℝ) = (2 / c₀) * (c₀ / 2) := by field_simp [ne_of_gt hc₀_pos]
        _ = (2 / c₀) * (min (M : ℝ) (L / Real.log L))⁻¹ * ((c₀ / 2) * min (M : ℝ) (L / Real.log L)) := by
            field_simp [ne_of_gt hmin_pos]
        _ ≤ (2 / c₀) * (min (M : ℝ) (L / Real.log L))⁻¹ * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hn_ge_half (by positivity)
    have hpow := pow_le_pow_left₀ (by positivity) hinv_le s
    rw [inv_pow, mul_pow] at hpow
    have hmax : (min (M : ℝ) (L / Real.log L))⁻¹ ^ s = minimaxRate s M ε := by
      unfold minimaxRate
      rw [zpow_neg, zpow_natCast]
      rcases le_total (M : ℝ) (L / Real.log L) with hle | hle
      · rw [min_eq_left hle]
        have h1 : (Real.log L / L) ^ s ≤ ((M : ℝ) ^ s)⁻¹ := by
          rw [← inv_pow]
          apply pow_le_pow_left₀ (by positivity)
          have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
          have hinv := (inv_le_inv₀ (by positivity : 0 < L / Real.log L) hMpos).mpr hle
          simpa [inv_div] using hinv
        rw [max_eq_left h1, inv_pow]
      · rw [min_eq_right hle, inv_div]
        have h1 : ((M : ℝ) ^ s)⁻¹ ≤ (Real.log L / L) ^ s := by
          rw [← inv_pow]
          apply pow_le_pow_left₀ (by positivity)
          have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
          have := (inv_le_inv₀ hMpos (by positivity)).mpr hle
          simpa [inv_div] using this
        rw [max_eq_right h1]
    rwa [hmax] at hpow
  have hnoise_term : Real.exp (C₂ * n) * (C₃ * ε * Real.exp (C_K * n * Real.log n)) ≤
      K_noise * minimaxRate s M ε := by
    have hn_le_Ldiv : (n : ℝ) ≤ c₀ * (L / Real.log L) :=
      hn_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hc₀_pos))
    have hn_le_L : (n : ℝ) ≤ L := by
      calc (n : ℝ) ≤ c₀ * (L / Real.log L) := hn_le_Ldiv
        _ ≤ 1 * (L / 1) := by
            apply mul_le_mul hc₀_1 _ (by positivity) (by norm_num)
            exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (by norm_num) (by linarith)
        _ = L := by ring
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log L := Real.log_le_log hn_pos hn_le_L
    have hexp_sum : C₂ * (n : ℝ) + C_K * (n : ℝ) * Real.log (n : ℝ) ≤ L / 2 := by
      have h1 : C₂ * (n : ℝ) ≤ L / 4 := by
        calc C₂ * (n : ℝ) ≤ C₂ * (c₀ * (L / Real.log L)) :=
              mul_le_mul_of_nonneg_left hn_le_Ldiv (le_of_lt hC₂)
          _ = (C₂ * c₀) * (L / Real.log L) := by ring
          _ ≤ (1 / 4) * (L / 1) := by
              apply mul_le_mul _ _ (by positivity) (by norm_num)
              · calc C₂ * c₀ ≤ C₂ * (1 / (4 * C₂)) :=
                      mul_le_mul_of_nonneg_left hc₀_C2 (le_of_lt hC₂)
                  _ = 1 / 4 := by field_simp [ne_of_gt hC₂]
              · exact div_le_div_of_nonneg_left (le_of_lt hL_pos) (by norm_num) (by linarith)
          _ = L / 4 := by ring
      have h2 : C_K * (n : ℝ) * Real.log (n : ℝ) ≤ L / 4 := by
        have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn_ge1)
        calc C_K * (n : ℝ) * Real.log (n : ℝ)
            ≤ C_K * (c₀ * (L / Real.log L)) * Real.log L :=
              mul_le_mul (mul_le_mul_of_nonneg_left hn_le_Ldiv (le_of_lt hCK))
                hlogn_le hlogn_nn (by positivity)
          _ = (C_K * c₀) * L := by field_simp [ne_of_gt hlogL_pos]
          _ ≤ (1 / 4) * L := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hL_pos)
              calc C_K * c₀ ≤ C_K * (1 / (4 * C_K)) :=
                    mul_le_mul_of_nonneg_left hc₀_CK (le_of_lt hCK)
                _ = 1 / 4 := by field_simp [ne_of_gt hCK]
          _ = L / 4 := by ring
      linarith
    have hε_eq : ε = Real.exp (-L) := by
      dsimp only [L]
      rw [Real.exp_neg, Real.exp_log (div_pos one_pos hε.1), one_div, inv_inv]
    have hcombine : Real.exp (C₂ * n) * (C₃ * ε * Real.exp (C_K * n * Real.log n)) ≤
        C₃ * Real.exp (-(1 / 2 * L)) := by
      rw [hε_eq]
      have hlhs : Real.exp (C₂ * n) * (C₃ * Real.exp (-L) * Real.exp (C_K * n * Real.log n)) =
          C₃ * Real.exp (C₂ * n + C_K * n * Real.log n - L) := by
        rw [show C₂ * (n : ℝ) + C_K * n * Real.log n - L =
            C₂ * n + (-L + C_K * n * Real.log n) by ring, Real.exp_add, Real.exp_add]
        ring
      rw [hlhs]
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC₃)
      exact Real.exp_le_exp.mpr (by linarith)
    have hdecay := exp_neg_mul_le_pow_neg s (1 / 2) L (by norm_num) hL_pos
    have hL_le_rate : L ^ (-(s : ℤ)) ≤ minimaxRate s M ε := by
      unfold minimaxRate
      apply le_trans _ (le_max_right _ _)
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos)
    calc Real.exp (C₂ * n) * (C₃ * ε * Real.exp (C_K * n * Real.log n))
        ≤ C₃ * Real.exp (-(1 / 2 * L)) := hcombine
      _ ≤ C₃ * (((s.factorial : ℝ) / (1 / 2 : ℝ) ^ s) * L ^ (-(s : ℤ))) :=
          mul_le_mul_of_nonneg_left hdecay (le_of_lt hC₃)
      _ = K_noise * L ^ (-(s : ℤ)) := by dsimp only [K_noise]; ring
      _ ≤ K_noise * minimaxRate s M ε := by
          have hKn : 0 ≤ K_noise := by
            have hfact : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
            dsimp only [K_noise]; positivity
          exact mul_le_mul_of_nonneg_left hL_le_rate hKn
  have htail_term : Real.exp (C₂ * n) * (C₃ * Real.exp (-(A * n))) ≤
      K_tail * (n : ℝ) ^ (-(s : ℤ)) := by
    have h1 : Real.exp (C₂ * n) * (C₃ * Real.exp (-(A * n))) =
        C₃ * Real.exp (-((A - C₂) * n)) := by
      rw [show -((A - C₂) * (n : ℝ)) = C₂ * n + -(A * n) by ring, Real.exp_add]
      ring
    rw [h1]
    have hdecay := exp_neg_mul_le_pow_neg s (A - C₂) n (sub_pos.mpr hA) hn_pos
    calc C₃ * Real.exp (-((A - C₂) * n))
        ≤ C₃ * (((s.factorial : ℝ) / (A - C₂) ^ s) * (n : ℝ) ^ (-(s : ℤ))) :=
          mul_le_mul_of_nonneg_left hdecay (le_of_lt hC₃)
      _ = K_tail * (n : ℝ) ^ (-(s : ℤ)) := by dsimp only [K_tail]; ring
  refine ⟨hn_ge1, ?_⟩
  have hcomb : C₁ * (n : ℝ) ^ (-(s : ℤ)) +
      Real.exp (C₂ * n) *
        (C₃ * ε * Real.exp (C_K * n * Real.log n) + C₃ * Real.exp (-(A * n))) ≤
      (C₁ + K_tail) * (n : ℝ) ^ (-(s : ℤ)) + K_noise * minimaxRate s M ε := by
    rw [mul_add]
    linarith [hnoise_term, htail_term]
  have hfin : (C₁ + K_tail) * (n : ℝ) ^ (-(s : ℤ)) + K_noise * minimaxRate s M ε ≤
      C_up * minimaxRate s M ε := by
    have hKT_nn : 0 ≤ C₁ + K_tail := by
      have : 0 < A - C₂ := sub_pos.mpr hA
      have : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
      positivity
    have h1 := mul_le_mul_of_nonneg_left hn_inv hKT_nn
    dsimp only [C_up]
    linarith
  exact hcomb.trans hfin

private lemma iteratedDeriv_comp_affine (f : ℝ → ℝ) (α β : ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) f →
      iteratedDeriv k (fun x => f (α * x + β)) t = α ^ k * iteratedDeriv k f (α * t + β) := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
      intro t hf
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : iteratedDeriv k (fun x => f (α * x + β)) =
          fun x => α ^ k * iteratedDeriv k f (α * x + β) :=
        funext fun x => ih x hf
      rw [hfun, deriv_const_mul_field]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) (α * t + β) :=
        (hf.differentiable_iteratedDeriv k (by exact_mod_cast ENat.natCast_lt_top k)) _
      have haff : HasDerivAt (fun x : ℝ => α * x + β) α t := by
        simpa using ((hasDerivAt_id t).const_mul α).add_const β
      have hcomp := (hdiff.hasDerivAt.comp t haff).deriv
      dsimp only [Function.comp_def] at hcomp
      rw [hcomp]
      ring

private lemma disjoint_cs_bump_family (s : ℕ) (T amin a₀ amax H : ℝ)
    (_hs : 1 ≤ s) (hT : 0 < T) (hamin : 0 < amin) (hlo : amin < a₀) (hhi : a₀ < amax) (hH : a₀ < H) :
    ∃ c_b : ℝ, 0 < c_b ∧
      ∀ q : ℕ, 1 ≤ q →
        ∃ ψ : Fin q → ℝ → ℝ,
          (∀ j : Fin q, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ ∀ t : ℝ, t ∉ Set.Ioo 0 T → ψ j t = 0) ∧
          (∀ j₁ j₂ : Fin q, ∀ t : ℝ, j₁ ≠ j₂ → ψ j₁ t = 0 ∨ ψ j₂ t = 0) ∧
          (∀ j : Fin q, ∃ t_j ∈ Set.Ioo 0 T, ψ j t_j = c_b * (q : ℝ) ^ (-(s : ℤ))) ∧
          (∀ u : Fin q → ℝ, (∀ j : Fin q, |u j| ≤ 1) →
            let a_u : ℝ → ℝ := fun t => a₀ + ∑ j : Fin q, u j * ψ j t
            let a_neg : ℝ → ℝ := fun t => a₀ - ∑ j : Fin q, u j * ψ j t
            (∀ t : ℝ, T ≤ t → a_u t = a₀) ∧
            (∀ t : ℝ, 0 ≤ t → amin ≤ a_u t ∧ a_u t ≤ amax) ∧
            (∀ k ≤ s, ∀ t : ℝ, 0 ≤ t → |iteratedDeriv k a_u t| ≤ H) ∧
            ((∃ j : Fin q, |u j| = 1) →
              ∃ t ∈ Set.Ioo 0 T, 2 * c_b * (q : ℝ) ^ (-(s : ℤ)) ≤ |a_u t - a_neg t|)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hb_sm : ContDiff ℝ (⊤ : ℕ∞) b := b.contDiff
  have hb_supp : ∀ x : ℝ, (1 / 2 : ℝ) ≤ |x| → b x = 0 := by
    intro x hx
    apply b.zero_of_le_dist
    change b.rOut ≤ dist x 0
    rw [Real.dist_eq, sub_zero]
    exact hx
  have hb_bd : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |iteratedDeriv k b x| ≤ M := by
    intro k
    have hcont : Continuous (fun x : ℝ => |iteratedDeriv k b x|) :=
      (hb_sm.continuous_iteratedDeriv k (by simp)).abs
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont.continuousOn
    refine ⟨|iteratedDeriv k b x₀| + 1, by positivity, fun x => ?_⟩
    by_cases hx : |x| ≤ 1
    · have hmem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
      have hle : |iteratedDeriv k b x| ≤ |iteratedDeriv k b x₀| := hx₀ hmem
      linarith
    · push Not at hx
      have hev : (b : ℝ → ℝ) =ᶠ[nhds x] (0 : ℝ → ℝ) := by
        have hopen : IsOpen {y : ℝ | (1 / 2 : ℝ) < |y|} := isOpen_lt continuous_const continuous_abs
        filter_upwards [hopen.mem_nhds (by linarith : (1 / 2 : ℝ) < |x|)] with y hy
        exact hb_supp y (le_of_lt hy)
      rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero, abs_zero]
      positivity
  choose M_b hMb_pos hMb_le using hb_bd
  let M_all : ℝ := ∑ k ∈ Finset.range (s + 1), M_b k * (1 / T) ^ k
  have hMall_pos : 0 < M_all := by
    have h0 : 0 < M_b 0 * (1 / T) ^ 0 := by simpa using hMb_pos 0
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (f := fun k => M_b k * (1 / T) ^ k)
      (fun k _ => by have := hMb_pos k; positivity)
      (Finset.mem_range.mpr (Nat.zero_lt_succ s)))
  let margin : ℝ := min (a₀ - amin) (min (amax - a₀) (H - a₀))
  have hmargin_pos : 0 < margin := by
    dsimp only [margin]
    exact lt_min (sub_pos.mpr hlo) (lt_min (sub_pos.mpr hhi) (sub_pos.mpr hH))
  let c_b : ℝ := min margin (margin / M_all)
  have hcb_pos : 0 < c_b := lt_min hmargin_pos (div_pos hmargin_pos hMall_pos)
  refine ⟨c_b, hcb_pos, ?_⟩
  intro q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let ctr : Fin q → ℝ := fun j => (2 * (j.val : ℝ) + 1) * T / (2 * (q : ℝ))
  let ψ : Fin q → ℝ → ℝ := fun j t =>
    c_b * (q : ℝ) ^ (-(s : ℤ)) * b ((q : ℝ) / T * (t - ctr j))
  have hψ_sm : ∀ j : Fin q, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := fun j => by
    unfold ψ
    refine contDiff_const.mul (hb_sm.comp ?_)
    fun_prop
  have hψ_supp_cell : ∀ (j : Fin q) (t : ℝ),
      t ∉ Set.Ioo ((j.val : ℝ) * T / (q : ℝ)) (((j.val : ℝ) + 1) * T / (q : ℝ)) → ψ j t = 0 := by
    intro j t ht
    unfold ψ
    have hge : (1 / 2 : ℝ) ≤ |(q : ℝ) / T * (t - ctr j)| := by
      have hnot : t ≤ (j.val : ℝ) * T / (q : ℝ) ∨ ((j.val : ℝ) + 1) * T / (q : ℝ) ≤ t := by
        by_contra h
        push Not at h
        exact ht ⟨h.1, h.2⟩
      rw [abs_mul, abs_of_pos (div_pos hq_pos hT)]
      rcases hnot with h1 | h2
      · have hdiff : (T / (2 * (q : ℝ))) ≤ ctr j - t := by
          have h1' : (j.val : ℝ) * T / (q : ℝ) = ctr j - T / (2 * (q : ℝ)) := by
            dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
          linarith
        have habs : T / (2 * (q : ℝ)) ≤ |t - ctr j| := by
          rw [abs_sub_comm]
          exact hdiff.trans (le_abs_self _)
        calc (1 / 2 : ℝ) = (q : ℝ) / T * (T / (2 * (q : ℝ))) := by
              field_simp [ne_of_gt hq_pos, ne_of_gt hT]
          _ ≤ (q : ℝ) / T * |t - ctr j| := mul_le_mul_of_nonneg_left habs (by positivity)
      · have hdiff : (T / (2 * (q : ℝ))) ≤ t - ctr j := by
          have h2' : ((j.val : ℝ) + 1) * T / (q : ℝ) = ctr j + T / (2 * (q : ℝ)) := by
            dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
          linarith
        have habs : T / (2 * (q : ℝ)) ≤ |t - ctr j| := hdiff.trans (le_abs_self _)
        calc (1 / 2 : ℝ) = (q : ℝ) / T * (T / (2 * (q : ℝ))) := by
              field_simp [ne_of_gt hq_pos, ne_of_gt hT]
          _ ≤ (q : ℝ) / T * |t - ctr j| := mul_le_mul_of_nonneg_left habs (by positivity)
    rw [hb_supp _ hge, mul_zero]
  have hcell_sub : ∀ j : Fin q,
      Set.Ioo ((j.val : ℝ) * T / (q : ℝ)) (((j.val : ℝ) + 1) * T / (q : ℝ)) ⊆ Set.Ioo 0 T := by
    intro j t ht
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ (j.val : ℝ) * T / (q : ℝ) := by positivity
      linarith [ht.1]
    · have hj1 : ((j.val : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast j.isLt
      have : ((j.val : ℝ) + 1) * T / (q : ℝ) ≤ T := by
        rw [div_le_iff₀ hq_pos]; nlinarith
      linarith [ht.2]
  have hdisj_cell : ∀ (j₁ j₂ : Fin q) (t : ℝ), j₁ ≠ j₂ →
      ¬ (t ∈ Set.Ioo ((j₁.val : ℝ) * T / (q : ℝ)) (((j₁.val : ℝ) + 1) * T / (q : ℝ)) ∧
         t ∈ Set.Ioo ((j₂.val : ℝ) * T / (q : ℝ)) (((j₂.val : ℝ) + 1) * T / (q : ℝ))) := by
    intro j₁ j₂ t hne ⟨h1, h2⟩
    have hlt_or : j₁.val + 1 ≤ j₂.val ∨ j₂.val + 1 ≤ j₁.val := by
      have : j₁.val ≠ j₂.val := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have hle : ((j₁.val : ℝ) + 1) * T / (q : ℝ) ≤ (j₂.val : ℝ) * T / (q : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hq_pos)
        have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      linarith [h1.2, h2.1]
    · have hle : ((j₂.val : ℝ) + 1) * T / (q : ℝ) ≤ (j₁.val : ℝ) * T / (q : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hq_pos)
        have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hlt
        nlinarith
      linarith [h2.2, h1.1]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨hψ_sm j, fun t ht => hψ_supp_cell j t fun h => ht (hcell_sub j h)⟩
  · intro j₁ j₂ t hne
    by_cases h1 : t ∈ Set.Ioo ((j₁.val : ℝ) * T / (q : ℝ)) (((j₁.val : ℝ) + 1) * T / (q : ℝ))
    · right
      exact hψ_supp_cell j₂ t fun h2 => hdisj_cell j₁ j₂ t hne ⟨h1, h2⟩
    · left
      exact hψ_supp_cell j₁ t h1
  · intro j
    refine ⟨ctr j, ?_, ?_⟩
    · refine hcell_sub j ⟨?_, ?_⟩
      · have h1 : (j.val : ℝ) * T / (q : ℝ) = ctr j - T / (2 * (q : ℝ)) := by
          dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
        have hpos : 0 < T / (2 * (q : ℝ)) := by positivity
        linarith
      · have h2 : ((j.val : ℝ) + 1) * T / (q : ℝ) = ctr j + T / (2 * (q : ℝ)) := by
          dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
        have hpos : 0 < T / (2 * (q : ℝ)) := by positivity
        linarith
    · unfold ψ
      rw [sub_self, mul_zero, b.one_of_mem_closedBall (by simp [b]), mul_one]
  · intro u hu a_u a_neg
    have hψ_deriv_bd : ∀ (j : Fin q) (k : ℕ), k ≤ s → ∀ t : ℝ,
        |iteratedDeriv k (ψ j) t| ≤ margin := by
      intro j k hk t
      have hψ_eq : ψ j = fun x =>
          c_b * (q : ℝ) ^ (-(s : ℤ)) * b ((q : ℝ) / T * x + -((q : ℝ) / T * ctr j)) := by
        funext x; unfold ψ; congr 2; ring
      rw [hψ_eq, iteratedDeriv_const_mul_field, iteratedDeriv_comp_affine b _ _ k t hb_sm,
        abs_mul, abs_mul, abs_mul, abs_of_pos hcb_pos, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (-(s : ℤ))),
        abs_pow, abs_of_pos (div_pos hq_pos hT)]
      have hqk : (q : ℝ) ^ (-(s : ℤ)) * ((q : ℝ) / T) ^ k ≤ (1 / T) ^ k := by
        rw [div_pow, one_div_pow, zpow_neg, zpow_natCast]
        have hqpow : (q : ℝ) ^ k ≤ (q : ℝ) ^ s := pow_le_pow_right₀ hq1 hk
        have h1 : ((q : ℝ) ^ s)⁻¹ * (q : ℝ) ^ k ≤ 1 := by
          rw [inv_mul_le_iff₀ (by positivity)]
          linarith
        calc ((q : ℝ) ^ s)⁻¹ * ((q : ℝ) ^ k / T ^ k)
            = (((q : ℝ) ^ s)⁻¹ * (q : ℝ) ^ k) * (T ^ k)⁻¹ := by ring
          _ ≤ 1 * (T ^ k)⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 / T ^ k := by ring
      have hMk : M_b k * (1 / T) ^ k ≤ M_all :=
        Finset.single_le_sum (f := fun m => M_b m * (1 / T) ^ m)
          (fun m _ => by have := hMb_pos m; positivity)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      calc c_b * (q : ℝ) ^ (-(s : ℤ)) * (((q : ℝ) / T) ^ k * |iteratedDeriv k b _|)
          = c_b * ((q : ℝ) ^ (-(s : ℤ)) * ((q : ℝ) / T) ^ k * |iteratedDeriv k b _|) := by ring
        _ ≤ c_b * ((1 / T) ^ k * M_b k) := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hcb_pos)
            exact mul_le_mul hqk (hMb_le k _) (abs_nonneg _) (by positivity)
        _ = c_b * (M_b k * (1 / T) ^ k) := by ring
        _ ≤ c_b * M_all := mul_le_mul_of_nonneg_left hMk (le_of_lt hcb_pos)
        _ ≤ (margin / M_all) * M_all := mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hMall_pos)
        _ = margin := div_mul_cancel₀ _ (ne_of_gt hMall_pos)
    have hψ_val_bd : ∀ (j : Fin q) (t : ℝ), |ψ j t| ≤ margin := by
      intro j t
      unfold ψ
      rw [abs_mul, abs_mul, abs_of_pos hcb_pos, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ (-(s : ℤ))),
        abs_of_nonneg (b.nonneg' _)]
      have hqs : (q : ℝ) ^ (-(s : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hq1)
      have hb1 : b ((q : ℝ) / T * (t - ctr j)) ≤ 1 := b.le_one
      have hcb_le : c_b ≤ margin := min_le_left _ _
      calc c_b * (q : ℝ) ^ (-(s : ℤ)) * b ((q : ℝ) / T * (t - ctr j))
          ≤ margin * 1 * 1 := by
            have h1 : c_b * (q : ℝ) ^ (-(s : ℤ)) ≤ margin * 1 :=
              mul_le_mul hcb_le hqs (by positivity) (le_of_lt hmargin_pos)
            exact mul_le_mul h1 hb1 (b.nonneg' _) (by positivity)
        _ = margin := by ring
    have hsum_bd : ∀ t : ℝ, |∑ j : Fin q, u j * ψ j t| ≤ margin := by
      intro t
      by_cases hex : ∃ j₀ : Fin q, t ∈ Set.Ioo ((j₀.val : ℝ) * T / (q : ℝ)) (((j₀.val : ℝ) + 1) * T / (q : ℝ))
      · rcases hex with ⟨j₀, hj₀⟩
        have hsum_eq : ∑ j : Fin q, u j * ψ j t = u j₀ * ψ j₀ t := by
          refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ j₀) h)
          rw [hψ_supp_cell j t fun hj => hdisj_cell j₀ j t (Ne.symm hne) ⟨hj₀, hj⟩, mul_zero]
        rw [hsum_eq, abs_mul]
        calc |u j₀| * |ψ j₀ t| ≤ 1 * margin :=
              mul_le_mul (hu j₀) (hψ_val_bd j₀ t) (abs_nonneg _) (by norm_num)
          _ = margin := one_mul _
      · push Not at hex
        have hsum0 : ∑ j : Fin q, u j * ψ j t = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hψ_supp_cell j t (hex j), mul_zero]
        rw [hsum0, abs_zero]
        exact le_of_lt hmargin_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      dsimp only [a_u]
      have h0 : ∑ j : Fin q, u j * ψ j t = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [hψ_supp_cell j t fun h => by linarith [(hcell_sub j h).2], mul_zero]
      rw [h0, add_zero]
    · intro t _
      have hbd := hsum_bd t
      have hm1 : margin ≤ a₀ - amin := min_le_left _ _
      have hm2 : margin ≤ amax - a₀ := (min_le_right _ _).trans (min_le_left _ _)
      have habs := abs_le.mp hbd
      dsimp only [a_u]
      constructor <;> linarith
    · intro k hk t _
      by_cases hk0 : k = 0
      · subst hk0
        simp only [iteratedDeriv_zero]
        dsimp only [a_u]
        have hbd := hsum_bd t
        have hm3 : margin ≤ H - a₀ := (min_le_right _ _).trans (min_le_right _ _)
        calc |a₀ + ∑ j : Fin q, u j * ψ j t|
            ≤ |a₀| + |∑ j : Fin q, u j * ψ j t| := abs_add_le _ _
          _ ≤ a₀ + margin := by rw [abs_of_pos (lt_trans hamin hlo)]; linarith
          _ ≤ H := by linarith
      · have hderiv_sum : iteratedDeriv k a_u t = ∑ j : Fin q, u j * iteratedDeriv k (ψ j) t := by
          have ha_eq : a_u = (fun _ => a₀) + fun x => ∑ j : Fin q, u j * ψ j x := rfl
          have hle_k : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
            exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
          rw [ha_eq, iteratedDeriv_add (contDiff_const.contDiffAt.of_le le_top)
            ((ContDiff.sum fun j _ => contDiff_const.mul (hψ_sm j)).contDiffAt.of_le hle_k)]
          have hconst0 : iteratedDeriv k (fun _ : ℝ => a₀) t = 0 := by
            rcases Nat.exists_eq_succ_of_ne_zero hk0 with ⟨m, rfl⟩
            rw [iteratedDeriv_succ']
            have : deriv (fun _ : ℝ => a₀) = (0 : ℝ → ℝ) := funext fun x => deriv_const x a₀
            rw [this, iteratedDeriv_const_zero]
          rw [hconst0, zero_add]
          have hfin_sum : ∀ (S : Finset (Fin q)),
              iteratedDeriv k (fun x => ∑ j ∈ S, u j * ψ j x) t =
                ∑ j ∈ S, u j * iteratedDeriv k (ψ j) t := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
                change iteratedDeriv k (0 : ℝ → ℝ) t = 0
                simp
            | insert j S hj ih =>
                have heq : (fun x => ∑ i ∈ insert j S, u i * ψ i x) =
                    (fun x => u j * ψ j x) + (fun x => ∑ i ∈ S, u i * ψ i x) := by
                  funext x; exact Finset.sum_insert hj
                rw [heq, iteratedDeriv_add ((contDiff_const.mul (hψ_sm j)).contDiffAt.of_le hle_k)
                  ((ContDiff.sum fun i _ => contDiff_const.mul (hψ_sm i)).contDiffAt.of_le hle_k),
                  iteratedDeriv_const_mul_field, ih, Finset.sum_insert hj]
          exact hfin_sum Finset.univ
        rw [hderiv_sum]
        have hsingle : |∑ j : Fin q, u j * iteratedDeriv k (ψ j) t| ≤ margin := by
          have hvanish_off : ∀ j : Fin q,
              t ∉ Set.Ioo ((j.val : ℝ) * T / (q : ℝ)) (((j.val : ℝ) + 1) * T / (q : ℝ)) →
              iteratedDeriv k (ψ j) t = 0 := by
            intro j hnot
            have hcont_dk : Continuous (iteratedDeriv k (ψ j)) :=
              (hψ_sm j).continuous_iteratedDeriv k (by simp)
            have hnot_open : t ≤ (j.val : ℝ) * T / (q : ℝ) ∨ ((j.val : ℝ) + 1) * T / (q : ℝ) ≤ t := by
              by_contra h; push Not at h; exact hnot ⟨h.1, h.2⟩
            rcases hnot_open with hle | hge
            · have hzero_left : ∀ x ∈ Set.Iio ((j.val : ℝ) * T / (q : ℝ)), iteratedDeriv k (ψ j) x = 0 := by
                intro x hx
                have hx' : x < (j.val : ℝ) * T / (q : ℝ) := hx
                have hev : ψ j =ᶠ[nhds x] (0 : ℝ → ℝ) := by
                  filter_upwards [Iio_mem_nhds hx'] with y hy
                  have hy' : y < (j.val : ℝ) * T / (q : ℝ) := hy
                  exact hψ_supp_cell j y fun h => by linarith [h.1]
                rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
              by_cases hlt : t < (j.val : ℝ) * T / (q : ℝ)
              · exact hzero_left t hlt
              · have heq : t = (j.val : ℝ) * T / (q : ℝ) := le_antisymm hle (not_lt.mp hlt)
                subst heq
                have ht1 : Filter.Tendsto (iteratedDeriv k (ψ j))
                    (nhdsWithin ((j.val : ℝ) * T / (q : ℝ)) (Set.Iio ((j.val : ℝ) * T / (q : ℝ))))
                    (nhds (iteratedDeriv k (ψ j) ((j.val : ℝ) * T / (q : ℝ)))) :=
                  hcont_dk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have ht0 : Filter.Tendsto (iteratedDeriv k (ψ j))
                    (nhdsWithin ((j.val : ℝ) * T / (q : ℝ)) (Set.Iio ((j.val : ℝ) * T / (q : ℝ)))) (nhds 0) :=
                  tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
                    (hzero_left x hx).symm)
                exact tendsto_nhds_unique ht1 ht0
            · have hzero_right : ∀ x ∈ Set.Ioi (((j.val : ℝ) + 1) * T / (q : ℝ)), iteratedDeriv k (ψ j) x = 0 := by
                intro x hx
                have hx' : ((j.val : ℝ) + 1) * T / (q : ℝ) < x := hx
                have hev : ψ j =ᶠ[nhds x] (0 : ℝ → ℝ) := by
                  filter_upwards [Ioi_mem_nhds hx'] with y hy
                  have hy' : ((j.val : ℝ) + 1) * T / (q : ℝ) < y := hy
                  exact hψ_supp_cell j y fun h => by linarith [h.2]
                rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_zero]
              by_cases hgt : ((j.val : ℝ) + 1) * T / (q : ℝ) < t
              · exact hzero_right t hgt
              · have heq : t = ((j.val : ℝ) + 1) * T / (q : ℝ) := le_antisymm (not_lt.mp hgt) hge
                subst heq
                have ht1 : Filter.Tendsto (iteratedDeriv k (ψ j))
                    (nhdsWithin (((j.val : ℝ) + 1) * T / (q : ℝ)) (Set.Ioi (((j.val : ℝ) + 1) * T / (q : ℝ))))
                    (nhds (iteratedDeriv k (ψ j) (((j.val : ℝ) + 1) * T / (q : ℝ)))) :=
                  hcont_dk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
                have ht0 : Filter.Tendsto (iteratedDeriv k (ψ j))
                    (nhdsWithin (((j.val : ℝ) + 1) * T / (q : ℝ)) (Set.Ioi (((j.val : ℝ) + 1) * T / (q : ℝ)))) (nhds 0) :=
                  tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
                    (hzero_right x hx).symm)
                exact tendsto_nhds_unique ht1 ht0
          by_cases hex2 : ∃ j₀ : Fin q, t ∈ Set.Ioo ((j₀.val : ℝ) * T / (q : ℝ)) (((j₀.val : ℝ) + 1) * T / (q : ℝ))
          · rcases hex2 with ⟨j₀, hj₀⟩
            have hsum_eq : ∑ j : Fin q, u j * iteratedDeriv k (ψ j) t = u j₀ * iteratedDeriv k (ψ j₀) t := by
              refine Finset.sum_eq_single j₀ (fun j _ hne => ?_) (fun h => absurd (Finset.mem_univ j₀) h)
              rw [hvanish_off j fun hj => hdisj_cell j₀ j t (Ne.symm hne) ⟨hj₀, hj⟩, mul_zero]
            rw [hsum_eq, abs_mul]
            calc |u j₀| * |iteratedDeriv k (ψ j₀) t| ≤ 1 * margin :=
                  mul_le_mul (hu j₀) (hψ_deriv_bd j₀ k hk t) (abs_nonneg _) (by norm_num)
              _ = margin := one_mul _
          · push Not at hex2
            have h0 : ∑ j : Fin q, u j * iteratedDeriv k (ψ j) t = 0 :=
              Finset.sum_eq_zero fun j _ => by rw [hvanish_off j (hex2 j), mul_zero]
            rw [h0, abs_zero]
            exact le_of_lt hmargin_pos
        have hm3 : margin ≤ H - a₀ := (min_le_right _ _).trans (min_le_right _ _)
        linarith
    · rintro ⟨j₀, hj₀⟩
      have hmem : ctr j₀ ∈ Set.Ioo ((j₀.val : ℝ) * T / (q : ℝ)) (((j₀.val : ℝ) + 1) * T / (q : ℝ)) := by
        refine ⟨?_, ?_⟩
        · have h1 : (j₀.val : ℝ) * T / (q : ℝ) = ctr j₀ - T / (2 * (q : ℝ)) := by
            dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
          have hpos : 0 < T / (2 * (q : ℝ)) := by positivity
          linarith
        · have h2 : ((j₀.val : ℝ) + 1) * T / (q : ℝ) = ctr j₀ + T / (2 * (q : ℝ)) := by
            dsimp only [ctr]; field_simp [ne_of_gt hq_pos]; ring
          have hpos : 0 < T / (2 * (q : ℝ)) := by positivity
          linarith
      refine ⟨ctr j₀, hcell_sub j₀ hmem, ?_⟩
      have hsum_eq : ∑ j : Fin q, u j * ψ j (ctr j₀) = u j₀ * (c_b * (q : ℝ) ^ (-(s : ℤ))) := by
        rw [Finset.sum_eq_single j₀ (fun j _ hne => by
            rw [hψ_supp_cell j (ctr j₀) fun hj => hdisj_cell j₀ j (ctr j₀) (Ne.symm hne) ⟨hmem, hj⟩, mul_zero])
          (fun h => absurd (Finset.mem_univ j₀) h)]
        unfold ψ
        rw [sub_self, mul_zero, b.one_of_mem_closedBall (by simp [b]), mul_one]
      dsimp only [a_u, a_neg]
      rw [show (a₀ + ∑ j : Fin q, u j * ψ j (ctr j₀)) - (a₀ - ∑ j : Fin q, u j * ψ j (ctr j₀)) =
          2 * ∑ j : Fin q, u j * ψ j (ctr j₀) by ring, hsum_eq, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hj₀, one_mul,
        abs_of_pos (by positivity : 0 < c_b * (q : ℝ) ^ (-(s : ℤ)))]
      linarith

private lemma factorial_taylor_remainder (s : ℕ) (C₀ C₁ R : ℝ)
    (_hs : 1 ≤ s) (hC₀ : 0 < C₀) (_hC₁ : 0 < C₁) (hR : 0 < R) :
    ∃ C₂ C₃ C₄ c_low ε₀ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < c_low ∧ 0 < ε₀ ∧
      (∀ (c : ℕ → ℂ) (d : ℕ) (z : ℂ),
        1 ≤ d → 2 * R ≤ (d : ℝ) → ‖z‖ ≤ R →
        (∀ k : ℕ, d ≤ k → ‖c k‖ ≤ C₀ * Real.exp (C₁ * d) / (d : ℝ) ^ k) →
        ∑' k : ℕ, ‖c (d + k) * z ^ (d + k)‖ ≤ C₂ * (C₃ / (d : ℝ)) ^ d) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let L : ℝ := Real.log (1 / ε)
        let d : ℕ := Nat.ceil (C₄ * L / Real.log L)
        1 ≤ d ∧
        C₂ * (C₃ / (d : ℝ)) ^ d ≤ 2 * ε ∧
        c_low * (Real.log L / L) ^ s ≤ ((3 * d + 2 : ℝ) ^ (-(s : ℤ)))) := by
  let C₂ : ℝ := 2 * C₀
  let C₃ : ℝ := Real.exp C₁ * R
  let C₄ : ℝ := 6
  let c_low : ℝ := (1 / 25 : ℝ) ^ s
  let L₁ : ℝ := max (Real.exp 2) (max (C₃ ^ 2) (max (2 * Real.log (C₂ + 1)) 16))
  let ε₀ : ℝ := Real.exp (-L₁)
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le (Real.exp_pos 2) (le_max_left _ _)
  refine ⟨C₂, C₃, C₄, c_low, ε₀, hC₂_pos, hC₃_pos, by norm_num, by positivity, Real.exp_pos _, ?_, ?_⟩
  · intro c d z hd h2R hz hc
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hterm : ∀ k : ℕ, ‖c (d + k) * z ^ (d + k)‖ ≤
        C₀ * (C₃ / (d : ℝ)) ^ d * (1 / 2 : ℝ) ^ k := by
      intro k
      have hck := hc (d + k) (Nat.le_add_right d k)
      have hzk : ‖z ^ (d + k)‖ ≤ R ^ (d + k) := by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg z) hz (d + k)
      have hRd : R / (d : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc ‖c (d + k) * z ^ (d + k)‖
          = ‖c (d + k)‖ * ‖z ^ (d + k)‖ := norm_mul _ _
        _ ≤ (C₀ * Real.exp (C₁ * d) / (d : ℝ) ^ (d + k)) * R ^ (d + k) :=
            mul_le_mul hck hzk (norm_nonneg _) (by positivity)
        _ = C₀ * (Real.exp C₁ * R / (d : ℝ)) ^ d * (R / (d : ℝ)) ^ k := by
            rw [mul_comm C₁, Real.exp_nat_mul, pow_add, pow_add, div_pow, div_pow, mul_pow]
            field_simp [ne_of_gt hd_pos]
        _ ≤ C₀ * (C₃ / (d : ℝ)) ^ d * (1 / 2 : ℝ) ^ k := by
            apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRd k) (by positivity)
    have hsumm_rhs : Summable (fun k : ℕ => C₀ * (C₃ / (d : ℝ)) ^ d * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hsumm_lhs : Summable (fun k : ℕ => ‖c (d + k) * z ^ (d + k)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumm_rhs
    calc ∑' k : ℕ, ‖c (d + k) * z ^ (d + k)‖
        ≤ ∑' k : ℕ, (C₀ * (C₃ / (d : ℝ)) ^ d * (1 / 2 : ℝ) ^ k) :=
          hsumm_lhs.tsum_le_tsum hterm hsumm_rhs
      _ = C₀ * (C₃ / (d : ℝ)) ^ d * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = C₀ * (C₃ / (d : ℝ)) ^ d * (1 - 1 / 2 : ℝ)⁻¹ := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = C₂ * (C₃ / (d : ℝ)) ^ d := by dsimp only [C₂]; ring
  · intro ε hε L d
    have hL_gt : L₁ < L := by
      dsimp only [L]
      have h1 : Real.exp L₁ < 1 / ε := by
        rw [lt_div_iff₀ hε.1]
        calc Real.exp L₁ * ε < Real.exp L₁ * Real.exp (-L₁) :=
              mul_lt_mul_of_pos_left hε.2 (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 := Real.log_lt_log (Real.exp_pos L₁) h1
      rwa [Real.log_exp] at h2
    have hL_ge_e2 : Real.exp 2 ≤ L := (le_max_left _ _).trans (le_of_lt hL_gt)
    have hL_ge_C3sq : C₃ ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_of_lt hL_gt)
    have hL_ge_logC2 : 2 * Real.log (C₂ + 1) ≤ L :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_of_lt hL_gt)
    have hL_ge_16 : 16 ≤ L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (le_of_lt hL_gt)
    have hL_pos : 0 < L := by linarith
    have hlogL_ge2 : 2 ≤ Real.log L := by
      have h1 := Real.log_le_log (Real.exp_pos 2) hL_ge_e2
      rwa [Real.log_exp] at h1
    have hlogL_pos : 0 < Real.log L := by linarith
    have hlogL_le_sqrt : Real.log L ≤ Real.sqrt L := by
      have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L / 2 := by
        have h2 := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt L / 2 by positivity)
        have h3 : Real.log (Real.sqrt L / 2) = Real.log (Real.sqrt L) - Real.log 2 :=
          Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hL_pos)) (by norm_num)
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        linarith
      rw [Real.log_sqrt (le_of_lt hL_pos)] at h1
      linarith
    have hLdiv_ge1 : 1 ≤ L / Real.log L := by
      rw [le_div_iff₀ hlogL_pos]
      have h1 : 1 ≤ Real.sqrt L := by rw [Real.le_sqrt (by norm_num) (le_of_lt hL_pos)]; linarith
      nlinarith [Real.mul_self_sqrt (le_of_lt hL_pos)]
    have hd_ge : C₄ * L / Real.log L ≤ (d : ℝ) := Nat.le_ceil _
    have hd_ge1 : 1 ≤ d := by
      have : (1 : ℝ) ≤ (d : ℝ) := by
        have h6 : 6 * (L / Real.log L) = 6 * L / Real.log L := by ring
        dsimp only [C₄] at hd_ge
        linarith
      exact_mod_cast this
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    refine ⟨hd_ge1, ?_, ?_⟩
    · have h4 : 4 * Real.sqrt L / Real.log L ≤ (d : ℝ) / C₃ := by
        have hC3_le : C₃ ≤ Real.sqrt L := by
          rw [Real.le_sqrt (le_of_lt hC₃_pos) (le_of_lt hL_pos)]
          exact hL_ge_C3sq
        have h1 : Real.sqrt L ≤ L / C₃ := by
          rw [le_div_iff₀ hC₃_pos]
          calc Real.sqrt L * C₃ ≤ Real.sqrt L * Real.sqrt L :=
                mul_le_mul_of_nonneg_left hC3_le (Real.sqrt_nonneg _)
            _ = L := Real.mul_self_sqrt (le_of_lt hL_pos)
        calc 4 * Real.sqrt L / Real.log L ≤ 4 * (L / C₃) / Real.log L := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hlogL_pos); linarith
          _ ≤ (6 * L / Real.log L) / C₃ := by
              have hrew : 4 * (L / C₃) / Real.log L = (4 * L / Real.log L) / C₃ := by ring
              rw [hrew]
              exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogL_pos))
                (le_of_lt hC₃_pos)
          _ ≤ (d : ℝ) / C₃ := div_le_div_of_nonneg_right hd_ge (le_of_lt hC₃_pos)
      have hlog_ge : (1 / 4 : ℝ) * Real.log L ≤ Real.log ((d : ℝ) / C₃) := by
        have hlog4 := Real.log_le_log (by positivity) h4
        rw [Real.log_div (by positivity) (ne_of_gt hlogL_pos),
          Real.log_mul (by norm_num) (ne_of_gt (Real.sqrt_pos.mpr hL_pos)),
          Real.log_sqrt (le_of_lt hL_pos)] at hlog4
        have hsub : Real.log (Real.log L / 4) ≤ Real.log L / 4 - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div (ne_of_gt hlogL_pos) (by norm_num)] at hsub
        linarith
      have hprod_ge : (3 / 2 : ℝ) * L ≤ (d : ℝ) * Real.log ((d : ℝ) / C₃) := by
        calc (3 / 2 : ℝ) * L = (6 * L / Real.log L) * ((1 / 4 : ℝ) * Real.log L) := by
              field_simp [ne_of_gt hlogL_pos]; ring
          _ ≤ (d : ℝ) * Real.log ((d : ℝ) / C₃) :=
              mul_le_mul hd_ge hlog_ge (by positivity) (le_of_lt hd_pos)
      have hpow_eq : (C₃ / (d : ℝ)) ^ d = Real.exp (-((d : ℝ) * Real.log ((d : ℝ) / C₃))) := by
        have hpos : 0 < C₃ / (d : ℝ) := div_pos hC₃_pos hd_pos
        rw [← Real.exp_log (pow_pos hpos d), Real.log_pow, Real.log_div (ne_of_gt hC₃_pos) (ne_of_gt hd_pos),
          Real.log_div (ne_of_gt hd_pos) (ne_of_gt hC₃_pos)]
        congr 1; ring
      have hC2_le : C₂ ≤ Real.exp (L / 2) := by
        have h1 : Real.log (C₂ + 1) ≤ L / 2 := by linarith
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity)] at h2
        linarith
      have hε_eq : ε = Real.exp (-L) := by
        dsimp only [L]
        have hε1 : 0 < 1 / ε := div_pos one_pos hε.1
        rw [Real.exp_neg, Real.exp_log hε1, one_div, inv_inv]
      rw [hpow_eq, hε_eq]
      calc C₂ * Real.exp (-((d : ℝ) * Real.log ((d : ℝ) / C₃)))
          ≤ Real.exp (L / 2) * Real.exp (-(3 / 2 * L)) :=
            mul_le_mul hC2_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (-L) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 2 * Real.exp (-L) := by linarith [Real.exp_pos (-L)]
    · have hd_lt : (d : ℝ) < C₄ * L / Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h3d : (3 * (d : ℝ) + 2) ≤ 25 * (L / Real.log L) := by
        have h6 : 6 * L / Real.log L = 6 * (L / Real.log L) := by ring
        dsimp only [C₄] at hd_lt
        linarith
      have hinv : (1 / 25 : ℝ) * (Real.log L / L) ≤ (3 * (d : ℝ) + 2)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (by positivity)]
        calc 3 * (d : ℝ) + 2 ≤ 25 * (L / Real.log L) := h3d
          _ = ((1 / 25 : ℝ) * (Real.log L / L))⁻¹ := by
              field_simp [ne_of_gt hL_pos, ne_of_gt hlogL_pos]
      have hpow := pow_le_pow_left₀ (by positivity) hinv s
      rw [mul_pow, inv_pow] at hpow
      rw [zpow_neg, zpow_natCast]
      exact hpow

private lemma two_point_minimax_lower {α β : Type} (dist : α → α → ℝ) (a₁ a₂ : α) (y : β) (δ : ℝ)
    (htri : ∀ x z w : α, dist x z ≤ dist x w + dist w z)
    (hsym : ∀ x z : α, dist x z = dist z x)
    (hsep : 2 * δ ≤ dist a₁ a₂) (est : β → α) :
    δ ≤ max (dist (est y) a₁) (dist (est y) a₂) := by
  have h1 : dist a₁ a₂ ≤ dist a₁ (est y) + dist (est y) a₂ := htri a₁ a₂ (est y)
  rw [hsym a₁ (est y)] at h1
  rcases le_total (dist (est y) a₁) (dist (est y) a₂) with hle | hle
  · rw [max_eq_right hle]; linarith
  · rw [max_eq_left hle]; linarith

private lemma borsuk_ulam_1d (f : ℝ → ℝ) (hf : Continuous f)
    (hodd : ∀ θ : ℝ, f (θ + Real.pi) = -f θ) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ = 0 := by
  have hpi : f Real.pi = -f 0 := by simpa using hodd 0
  rcases le_total (f 0) 0 with hle | hge
  · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f Real.pi) := ⟨hle, by linarith⟩
    exact intermediate_value_Icc (le_of_lt Real.pi_pos) hf.continuousOn hmem
  · have hmem : (0 : ℝ) ∈ Set.Icc (f Real.pi) (f 0) := ⟨by linarith, hge⟩
    exact intermediate_value_Icc' (le_of_lt Real.pi_pos) hf.continuousOn hmem

/-- Target 12 (§§7.1–7.2, Theorem 1.6): Exact upper-bound rate balancing yielding
`O(max{M^{-s}, (log L / L)^s})`, smooth disjoint `C^s` constant-tail bump families with
antipodal uniform separation `≥ 2 c q^{-s}`, factorial Taylor remainder decay
`C₂ (C₃ / d)^d ≤ 2 ε` at `d = ⌈C₄ L / log L⌉`, two-point minimax risk lower-bound
reduction, and 1D Borsuk-Ulam antipodal zero theorem. -/
theorem t12_minimax_rate_balancing_and_lower_bound_estimates :
    (∀ (s : ℕ) (C₁ C₂ C₃ C_K A : ℝ),
      1 ≤ s → 0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < C_K → C₂ < A →
      ∃ c₀ C_up M₀ ε₀ : ℝ, 0 < c₀ ∧ 0 < C_up ∧ 0 < M₀ ∧ 0 < ε₀ ∧
        ∀ (M : ℕ) (ε : ℝ), M₀ ≤ (M : ℝ) → ε ∈ Set.Ioo 0 ε₀ →
          let L : ℝ := Real.log (1 / ε)
          let n : ℕ := Nat.floor (c₀ * min (M : ℝ) (L / Real.log L))
          1 ≤ n ∧
          C₁ * (n : ℝ) ^ (-(s : ℤ)) +
            Real.exp (C₂ * n) *
              (C₃ * ε * Real.exp (C_K * n * Real.log n) + C₃ * Real.exp (-(A * n))) ≤
            C_up * minimaxRate s M ε) ∧
    (∀ (s : ℕ) (T amin a₀ amax H : ℝ),
      1 ≤ s → 0 < T → 0 < amin → amin < a₀ → a₀ < amax → a₀ < H →
      ∃ c_b : ℝ, 0 < c_b ∧
        ∀ q : ℕ, 1 ≤ q →
          ∃ ψ : Fin q → ℝ → ℝ,
            (∀ j : Fin q, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ ∀ t : ℝ, t ∉ Set.Ioo 0 T → ψ j t = 0) ∧
            (∀ j₁ j₂ : Fin q, ∀ t : ℝ, j₁ ≠ j₂ → ψ j₁ t = 0 ∨ ψ j₂ t = 0) ∧
            (∀ j : Fin q, ∃ t_j ∈ Set.Ioo 0 T, ψ j t_j = c_b * (q : ℝ) ^ (-(s : ℤ))) ∧
            (∀ u : Fin q → ℝ, (∀ j : Fin q, |u j| ≤ 1) →
              let a_u : ℝ → ℝ := fun t => a₀ + ∑ j : Fin q, u j * ψ j t
              let a_neg : ℝ → ℝ := fun t => a₀ - ∑ j : Fin q, u j * ψ j t
              (∀ t : ℝ, T ≤ t → a_u t = a₀) ∧
              (∀ t : ℝ, 0 ≤ t → amin ≤ a_u t ∧ a_u t ≤ amax) ∧
              (∀ k ≤ s, ∀ t : ℝ, 0 ≤ t → |iteratedDeriv k a_u t| ≤ H) ∧
              ((∃ j : Fin q, |u j| = 1) →
                ∃ t ∈ Set.Ioo 0 T, 2 * c_b * (q : ℝ) ^ (-(s : ℤ)) ≤ |a_u t - a_neg t|))) ∧
    (∀ (s : ℕ) (C₀ C₁ R : ℝ),
      1 ≤ s → 0 < C₀ → 0 < C₁ → 0 < R →
      ∃ C₂ C₃ C₄ c_low ε₀ : ℝ, 0 < C₂ ∧ 0 < C₃ ∧ 0 < C₄ ∧ 0 < c_low ∧ 0 < ε₀ ∧
        (∀ (c : ℕ → ℂ) (d : ℕ) (z : ℂ),
          1 ≤ d → 2 * R ≤ (d : ℝ) → ‖z‖ ≤ R →
          (∀ k : ℕ, d ≤ k → ‖c k‖ ≤ C₀ * Real.exp (C₁ * d) / (d : ℝ) ^ k) →
          ∑' k : ℕ, ‖c (d + k) * z ^ (d + k)‖ ≤ C₂ * (C₃ / (d : ℝ)) ^ d) ∧
        (∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
          let L : ℝ := Real.log (1 / ε)
          let d : ℕ := Nat.ceil (C₄ * L / Real.log L)
          1 ≤ d ∧
          C₂ * (C₃ / (d : ℝ)) ^ d ≤ 2 * ε ∧
          c_low * (Real.log L / L) ^ s ≤ ((3 * d + 2 : ℝ) ^ (-(s : ℤ))))) ∧
    (∀ {α β : Type} (dist : α → α → ℝ) (a₁ a₂ : α) (y : β) (δ : ℝ),
      (∀ x z w : α, dist x z ≤ dist x w + dist w z) →
      (∀ x z : α, dist x z = dist z x) →
      2 * δ ≤ dist a₁ a₂ →
      ∀ est : β → α, δ ≤ max (dist (est y) a₁) (dist (est y) a₂)) ∧
    (∀ f : ℝ → ℝ, Continuous f → (∀ θ : ℝ, f (θ + Real.pi) = -f θ) →
      ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, f θ = 0) := by
  exact ⟨minimax_upper_rate_balancing,
    disjoint_cs_bump_family,
    factorial_taylor_remainder,
    fun dist a₁ a₂ y δ htri hsym hsep est => two_point_minimax_lower dist a₁ a₂ y δ htri hsym hsep est,
    borsuk_ulam_1d⟩

end TwoLocusContrasts
