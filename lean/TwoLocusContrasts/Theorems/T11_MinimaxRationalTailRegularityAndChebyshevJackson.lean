-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private lemma tailMatrixC_det_formula (aStar δ : ℝ) (r : ℂ) :
    Matrix.det (tailMatrixC aStar δ r) =
      ((2 * δ + 2 * aStar : ℝ) : ℂ) *
        ((r + ((2 * δ + 5 * aStar : ℝ) : ℂ)) * (2 * r + ((2 * δ + 3 * aStar : ℝ) : ℂ)) -
          ((4 * aStar ^ 2 : ℝ) : ℂ)) -
        ((4 * aStar ^ 3 : ℝ) : ℂ) := by
  unfold tailMatrixC matD matB
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val, Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.coe_algebraMap]
  push_cast
  ring

private lemma strict_diag_dom_det_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hdom : ∀ i : Fin n, (∑ j ∈ Finset.univ.erase i, ‖M i j‖) < ‖M i i‖) :
    M.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne
    funext i
    exact False.elim (by simpa [hempty] using Finset.mem_univ i)
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖) hne
  have hvi_pos : 0 < ‖v i‖ := by
    by_contra hle
    have h0 : ‖v i‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    apply hv_ne
    funext k
    have hk : ‖v k‖ ≤ 0 := h0 ▸ hi_max k (Finset.mem_univ k)
    exact norm_eq_zero.mp (le_antisymm hk (norm_nonneg _))
  have hrow : M i i * v i + ∑ j ∈ Finset.univ.erase i, M i j * v j = 0 := by
    have h := congrFun hv_zero i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hdiag_eq : M i i * v i = -∑ j ∈ Finset.univ.erase i, M i j * v j :=
    eq_neg_of_add_eq_zero_left hrow
  have hnorm_le : ‖M i i‖ * ‖v i‖ ≤ (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖v i‖ := by
    calc ‖M i i‖ * ‖v i‖ = ‖M i i * v i‖ := (norm_mul _ _).symm
      _ = ‖∑ j ∈ Finset.univ.erase i, M i j * v j‖ := by rw [hdiag_eq, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j * v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ => norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖M i j‖ * ‖v i‖ :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, ‖M i j‖) * ‖v i‖ := (Finset.sum_mul _ _ _).symm
  have hlt := mul_lt_mul_of_pos_right (hdom i) hvi_pos
  linarith

private lemma tailMatrixScaledC_dom (amin aStar δ : ℝ) (r : ℂ)
    (hamin : 0 < amin) (ha : amin ≤ aStar) (hδ : 0 ≤ δ) (hr : -(amin / 2) < r.re) :
    (∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i, ‖tailMatrixScaledC aStar δ r i j‖) <
        ‖tailMatrixScaledC aStar δ r i i‖) ∧
    Matrix.det (tailMatrixC aStar δ r) ≠ 0 := by
  have haStar : 0 < aStar := lt_of_lt_of_le hamin ha
  have hM : ∀ i j : Fin 3, tailMatrixScaledC aStar δ r i j =
      ((vecQ i : ℝ) : ℂ)⁻¹ * tailMatrixC aStar δ r i j * ((vecQ j : ℝ) : ℂ) := by
    intro i j
    unfold tailMatrixScaledC
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hFin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
    intro i; fin_cases i <;> simp
  have hdom : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i, ‖tailMatrixScaledC aStar δ r i j‖) <
        ‖tailMatrixScaledC aStar δ r i i‖ := by
    intro i
    rcases hFin3 i with rfl | rfl | rfl
    · have her : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [her, Finset.sum_pair (by decide)]
      simp only [hM, tailMatrixC, vecQ, matD, matB, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.coe_algebraMap]
      push_cast
      have h00 : ((4 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 1 - (aStar : ℂ) * (-2)) * 4) =
          ((2 * δ + 2 * aStar : ℝ) : ℂ) := by push_cast; ring
      have h01 : ((4 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 4) * 1) =
          -((aStar : ℂ)) := by ring
      have h02 : ((4 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 0) * 4) = 0 := by ring
      rw [h00, h01, h02, norm_neg, norm_zero, add_zero, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt haStar), Real.norm_of_nonneg (by linarith)]
      linarith
    · have her : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      rw [her, Finset.sum_pair (by decide)]
      simp only [hM, tailMatrixC, vecQ, matD, matB, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.coe_algebraMap]
      push_cast
      have h10 : ((1 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 0) * 4) = 0 := by ring
      have h12 : ((1 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 1) * 4) =
          -((4 * aStar : ℝ) : ℂ) := by push_cast; ring
      have h11 : ((1 : ℂ)⁻¹ * (r * 1 + (2 * (δ : ℂ)) * 1 - (aStar : ℂ) * (-5)) * 1) =
          r + ((2 * δ + 5 * aStar : ℝ) : ℂ) := by push_cast; ring
      rw [h10, h12, h11, norm_zero, zero_add, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      have hre : (r + ((2 * δ + 5 * aStar : ℝ) : ℂ)).re = r.re + 2 * δ + 5 * aStar := by
        simp; ring
      have hle := Complex.re_le_norm (r + ((2 * δ + 5 * aStar : ℝ) : ℂ))
      linarith
    · have her : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [her, Finset.sum_pair (by decide)]
      simp only [hM, tailMatrixC, vecQ, matD, matB, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, Complex.coe_algebraMap]
      push_cast
      have h20 : ((4 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 1) * 4) =
          -((aStar : ℂ)) := by ring
      have h21 : ((4 : ℂ)⁻¹ * (r * 0 + (2 * (δ : ℂ)) * 0 - (aStar : ℂ) * 4) * 1) =
          -((aStar : ℂ)) := by ring
      have h22 : ((4 : ℂ)⁻¹ * (r * 2 + (2 * (δ : ℂ)) * 1 - (aStar : ℂ) * (-3)) * 4) =
          2 * r + ((2 * δ + 3 * aStar : ℝ) : ℂ) := by push_cast; ring
      rw [h20, h21, h22, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt haStar)]
      have hre : (2 * r + ((2 * δ + 3 * aStar : ℝ) : ℂ)).re = 2 * r.re + 2 * δ + 3 * aStar := by
        simp; ring
      have hle := Complex.re_le_norm (2 * r + ((2 * δ + 3 * aStar : ℝ) : ℂ))
      linarith
  have hdet_scaled : (tailMatrixScaledC aStar δ r).det ≠ 0 :=
    strict_diag_dom_det_ne_zero _ hdom
  have hdet_eq : (tailMatrixScaledC aStar δ r).det = (tailMatrixC aStar δ r).det := by
    unfold tailMatrixScaledC
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    have hprod : (∏ i : Fin 3, ((vecQ i : ℝ) : ℂ)⁻¹) * (∏ i : Fin 3, ((vecQ i : ℝ) : ℂ)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun i _ => ?_
      have hqi : ((vecQ i : ℝ) : ℂ) ≠ 0 := by
        fin_cases i <;> simp [vecQ]
      exact inv_mul_cancel₀ hqi
    calc (∏ i : Fin 3, ((vecQ i : ℝ) : ℂ)⁻¹) * (tailMatrixC aStar δ r).det *
          (∏ i : Fin 3, ((vecQ i : ℝ) : ℂ))
        = ((∏ i : Fin 3, ((vecQ i : ℝ) : ℂ)⁻¹) * (∏ i : Fin 3, ((vecQ i : ℝ) : ℂ))) *
            (tailMatrixC aStar δ r).det := by ring
      _ = (tailMatrixC aStar δ r).det := by rw [hprod, one_mul]
  exact ⟨hdom, hdet_eq ▸ hdet_scaled⟩

private lemma tailMatrixC_det_lower_bound (amin aStar δ : ℝ) (r : ℂ)
    (hamin : 0 < amin) (ha : amin ≤ aStar) (hδ : 0 ≤ δ) (hr : -(amin / 4) ≤ r.re) :
    amin ^ 3 / 4 ≤ ‖Matrix.det (tailMatrixC aStar δ r)‖ := by
  have haStar : 0 < aStar := lt_of_lt_of_le hamin ha
  set cLead : ℂ := ((4 * (aStar + δ) : ℝ) : ℂ)
  have hcLead_ne : cLead ≠ 0 := by
    dsimp only [cLead]
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  set B : ℂ := ((6 * δ + 13 * aStar : ℝ) : ℂ) / 2
  set C0 : ℂ := (((2 * δ + 5 * aStar) * (2 * δ + 3 * aStar) - 4 * aStar ^ 2 : ℝ) : ℂ) / 2 -
    ((aStar ^ 3 : ℝ) : ℂ) / ((aStar + δ : ℝ) : ℂ)
  have hpoly : ∀ z : ℂ, Matrix.det (tailMatrixC aStar δ z) = cLead * (z ^ 2 + B * z + C0) := by
    intro z
    rw [tailMatrixC_det_formula]
    dsimp only [cLead, B, C0]
    push_cast
    have h2 : (aStar : ℂ) + (δ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [h2]
    ring
  set Δ : ℂ := (B / 2) ^ 2 - C0
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq Δ (by norm_num : (0 : ℕ) < 2)
  set r₁ : ℂ := -(B / 2) + s
  set r₂ : ℂ := -(B / 2) - s
  have hfac : ∀ z : ℂ, Matrix.det (tailMatrixC aStar δ z) = cLead * (z - r₁) * (z - r₂) := by
    intro z
    rw [hpoly z]
    have hq : z ^ 2 + B * z + C0 = (z - r₁) * (z - r₂) := by
      dsimp only [r₁, r₂]
      calc z ^ 2 + B * z + C0 = (z + B / 2) ^ 2 - Δ := by dsimp only [Δ]; ring
        _ = (z + B / 2) ^ 2 - s ^ 2 := by rw [hs]
        _ = (z - (-(B / 2) + s)) * (z - (-(B / 2) - s)) := by ring
    rw [hq]
    ring
  have hr₁_re : r₁.re ≤ -(amin / 2) := by
    by_contra hgt
    push Not at hgt
    have hne := (tailMatrixScaledC_dom amin aStar δ r₁ hamin ha hδ hgt).2
    rw [hfac r₁, sub_self, mul_zero, zero_mul] at hne
    exact hne rfl
  have hr₂_re : r₂.re ≤ -(amin / 2) := by
    by_contra hgt
    push Not at hgt
    have hne := (tailMatrixScaledC_dom amin aStar δ r₂ hamin ha hδ hgt).2
    rw [hfac r₂, sub_self, mul_zero] at hne
    exact hne rfl
  have hdist₁ : amin / 4 ≤ ‖r - r₁‖ := by
    have h1 : amin / 4 ≤ (r - r₁).re := by simp; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hdist₂ : amin / 4 ≤ ‖r - r₂‖ := by
    have h1 : amin / 4 ≤ (r - r₂).re := by simp; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hlead : 4 * amin ≤ ‖cLead‖ := by
    dsimp only [cLead]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  rw [hfac r, norm_mul, norm_mul]
  have hprod : (4 * amin) * (amin / 4) * (amin / 4) ≤ ‖cLead‖ * ‖r - r₁‖ * ‖r - r₂‖ := by
    have h12 : (4 * amin) * (amin / 4) ≤ ‖cLead‖ * ‖r - r₁‖ :=
      mul_le_mul hlead hdist₁ (by positivity) (norm_nonneg _)
    exact mul_le_mul h12 hdist₂ (by positivity) (by positivity)
  linarith

private lemma corner_iteratedDeriv_zero (a : ℝ → ℝ) (T aStar : ℝ) (s : ℕ)
    (hs : ContDiffAt ℝ s a T) (htail : ∀ t : ℝ, T ≤ t → a t = aStar)
    (k : ℕ) (hk1 : 1 ≤ k) (hks : k ≤ s) : iteratedDeriv k a T = 0 := by
  have hcont : ContinuousAt (iteratedDeriv k a) T := by
    have hf : ContinuousAt (iteratedFDeriv ℝ k a) T :=
      hs.continuousAt_iteratedFDeriv (by exact_mod_cast hks)
    have heq : iteratedDeriv k a = fun t => iteratedFDeriv ℝ k a t (fun _ => 1) := by
      funext t; exact iteratedDeriv_eq_iteratedFDeriv
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)).continuous.continuousAt.comp hf
  have hzero_on : ∀ t ∈ Set.Ioi T, iteratedDeriv k a t = 0 := by
    intro t ht
    have hev : a =ᶠ[nhds t] fun _ => aStar := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact htail u (le_of_lt hu)
    rw [hev.iteratedDeriv_eq k]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [iteratedDeriv_succ']
    have h0 : deriv (fun _ : ℝ => aStar) = (0 : ℝ → ℝ) := by
      funext x; exact deriv_const x aStar
    rw [h0, iteratedDeriv_const_zero]
  have htend : Filter.Tendsto (iteratedDeriv k a) (nhdsWithin T (Set.Ioi T))
      (nhds (iteratedDeriv k a T)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend0 : Filter.Tendsto (iteratedDeriv k a) (nhdsWithin T (Set.Ioi T)) (nhds 0) :=
    tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => (hzero_on t ht).symm)
  exact tendsto_nhds_unique htend htend0

private lemma moment_map_substitution (w : ℝ → ℝ) (C c h : ℝ) (_hc : 0 < c) (hh : 0 < h)
    (_hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_bd : ∀ x : ℝ, 0 ≤ x → |w x| ≤ C * Real.exp (-(c * x))) :
    (∀ y ∈ Set.Ioo (0 : ℝ) 1, |w (-(1 / h) * Real.log y)| ≤ C * y ^ (c / h)) ∧
    (∀ k : ℕ,
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ k * w (-(1 / h) * Real.log y) =
        h * laplaceReal w (((k : ℝ) + 1) * h)) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos (le_of_lt hy.1) (le_of_lt hy.2)
    have hx_nonneg : 0 ≤ -(1 / h) * Real.log y := by
      have : 0 ≤ -Real.log y := neg_nonneg.mpr hlog_neg
      have h1 : 0 ≤ 1 / h := by positivity
      nlinarith
    have h1 := hw_bd (-(1 / h) * Real.log y) hx_nonneg
    have hexp : Real.exp (-(c * (-(1 / h) * Real.log y))) = y ^ (c / h) := by
      rw [Real.rpow_def_of_pos hy.1]
      congr 1
      ring
    rwa [hexp] at h1
  · intro k
    let g : ℝ → ℝ := fun x => Real.exp (-(h * x))
    let g' : ℝ → ℝ := fun x => -h * Real.exp (-(h * x))
    have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' x) (Set.Ioi 0) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ => -(h * t)) (-h) x := by
        simpa using ((hasDerivAt_id' x).const_mul h).fun_neg
      have h1 := hd.exp
      convert h1.hasDerivWithinAt using 1
      ring
    have hinj : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
      intro x _ y _ hxy
      have h1 : -(h * x) = -(h * y) := Real.exp_injective hxy
      have hhne : h ≠ 0 := ne_of_gt hh
      nlinarith
    have himg : g '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx0 : 0 < x := Set.mem_Ioi.mp hx
        exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩
      · intro hy
        refine ⟨-(1 / h) * Real.log y, ?_, ?_⟩
        · have hlog : Real.log y < 0 := Real.log_neg hy.1 hy.2
          have h1 : 0 < 1 / h := by positivity
          change 0 < -(1 / h) * Real.log y
          nlinarith
        · dsimp only [g]
          have h1 : -(h * (-(1 / h) * Real.log y)) = Real.log y := by
            field_simp [ne_of_gt hh]
          rw [h1, Real.exp_log hy.1]
    have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hderiv hinj (fun y => y ^ k * w (-(1 / h) * Real.log y))
    rw [himg] at hsub
    rw [hsub]
    unfold laplaceReal
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have habs : |g' x| = h * Real.exp (-(h * x)) := by
      dsimp only [g']
      rw [abs_mul, abs_neg, abs_of_pos hh, abs_of_pos (Real.exp_pos _)]
    have hlog : -(1 / h) * Real.log (g x) = x := by
      dsimp only [g]
      rw [Real.log_exp]
      field_simp [ne_of_gt hh]
    rw [smul_eq_mul, habs, hlog]
    dsimp only [g]
    rw [← Real.exp_nat_mul]
    have hexp_mul : Real.exp (-(h * x)) * Real.exp ((k : ℝ) * -(h * x)) =
        Real.exp (-(((k : ℝ) + 1) * h * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc h * Real.exp (-(h * x)) * (Real.exp ((k : ℝ) * -(h * x)) * w x)
        = h * ((Real.exp (-(h * x)) * Real.exp ((k : ℝ) * -(h * x))) * w x) := by ring
      _ = h * (Real.exp (-(((k : ℝ) + 1) * h * x)) * w x) := by rw [hexp_mul]

private lemma polyL1Norm_eq_sum_range (P : Polynomial ℝ) (N : ℕ) (hN : P.natDegree ≤ N) :
    polyL1Norm P = ∑ k ∈ Finset.range (N + 1), |P.coeff k| := by
  unfold polyL1Norm
  refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
  · rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hN)
  · rw [Polynomial.notMem_support_iff.mp hk, abs_zero]

private lemma polyL1Norm_add_le (P Q : Polynomial ℝ) :
    polyL1Norm (P + Q) ≤ polyL1Norm P + polyL1Norm Q := by
  set N := max P.natDegree Q.natDegree
  have hPQ : (P + Q).natDegree ≤ N := (Polynomial.natDegree_add_le P Q).trans le_rfl
  rw [polyL1Norm_eq_sum_range (P + Q) N hPQ,
    polyL1Norm_eq_sum_range P N (le_max_left _ _),
    polyL1Norm_eq_sum_range Q N (le_max_right _ _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]
  exact abs_add_le _ _

private lemma polyL1Norm_neg (P : Polynomial ℝ) : polyL1Norm (-P) = polyL1Norm P := by
  unfold polyL1Norm
  rw [Polynomial.support_neg]
  refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_neg, abs_neg]

private lemma polyL1Norm_sub_le (P Q : Polynomial ℝ) :
    polyL1Norm (P - Q) ≤ polyL1Norm P + polyL1Norm Q := by
  rw [sub_eq_add_neg, ← polyL1Norm_neg Q]
  exact polyL1Norm_add_le P (-Q)

private lemma polyL1Norm_C_mul (c : ℝ) (P : Polynomial ℝ) :
    polyL1Norm (Polynomial.C c * P) = |c| * polyL1Norm P := by
  by_cases hc : c = 0
  · subst hc; simp [polyL1Norm]
  · set N := P.natDegree
    have hdeg : (Polynomial.C c * P).natDegree ≤ N :=
      (Polynomial.natDegree_C_mul_le c P)
    rw [polyL1Norm_eq_sum_range _ N hdeg, polyL1Norm_eq_sum_range P N le_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul, abs_mul]

private lemma polyL1Norm_X_mul (P : Polynomial ℝ) :
    polyL1Norm (Polynomial.X * P) = polyL1Norm P := by
  set N := P.natDegree
  have hdeg : (Polynomial.X * P).natDegree ≤ N + 1 := by
    calc (Polynomial.X * P).natDegree ≤ Polynomial.X.natDegree + P.natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 1 + N := by simp [N]
      _ = N + 1 := by ring
  rw [polyL1Norm_eq_sum_range _ (N + 1) hdeg, polyL1Norm_eq_sum_range P N le_rfl,
    Finset.sum_range_succ']
  simp [Polynomial.coeff_X_mul]

private lemma shiftedCheb_natDegree_le : ∀ r : ℕ, (shiftedCheb r).natDegree ≤ r
  | 0 => by simp [shiftedCheb]
  | 1 => by
      change (2 * Polynomial.X - 1 : Polynomial ℝ).natDegree ≤ 1
      calc (2 * Polynomial.X - 1 : Polynomial ℝ).natDegree
          ≤ max (2 * Polynomial.X : Polynomial ℝ).natDegree (1 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 1 := by
            simp only [max_le_iff, Polynomial.natDegree_one, zero_le, and_true]
            calc (2 * Polynomial.X : Polynomial ℝ).natDegree
                ≤ (2 : Polynomial ℝ).natDegree + Polynomial.X.natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 1 := by simp
  | n + 2 => by
      change ((4 * Polynomial.X - 2) * shiftedCheb (n + 1) - shiftedCheb n).natDegree ≤ n + 2
      have h1 := shiftedCheb_natDegree_le (n + 1)
      have h2 := shiftedCheb_natDegree_le n
      have hlin : (4 * Polynomial.X - 2 : Polynomial ℝ).natDegree ≤ 1 := by
        calc (4 * Polynomial.X - 2 : Polynomial ℝ).natDegree
            ≤ max (4 * Polynomial.X : Polynomial ℝ).natDegree (2 : Polynomial ℝ).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
              simp only [max_le_iff]
              refine ⟨?_, by simp⟩
              calc (4 * Polynomial.X : Polynomial ℝ).natDegree
                  ≤ (4 : Polynomial ℝ).natDegree + Polynomial.X.natDegree :=
                    Polynomial.natDegree_mul_le
                _ ≤ 1 := by simp
      calc ((4 * Polynomial.X - 2) * shiftedCheb (n + 1) - shiftedCheb n).natDegree
          ≤ max ((4 * Polynomial.X - 2) * shiftedCheb (n + 1)).natDegree (shiftedCheb n).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ n + 2 := by
            simp only [max_le_iff]
            refine ⟨?_, by omega⟩
            calc ((4 * Polynomial.X - 2) * shiftedCheb (n + 1)).natDegree
                ≤ (4 * Polynomial.X - 2 : Polynomial ℝ).natDegree + (shiftedCheb (n + 1)).natDegree :=
                  Polynomial.natDegree_mul_le
              _ ≤ 1 + (n + 1) := Nat.add_le_add hlin h1
              _ = n + 2 := by ring

private lemma shiftedCheb_l1_0 : polyL1Norm (shiftedCheb 0) = 1 := by
  rw [polyL1Norm_eq_sum_range (shiftedCheb 0) 0 (shiftedCheb_natDegree_le 0)]
  simp [shiftedCheb]

private lemma shiftedCheb_l1_1 : polyL1Norm (shiftedCheb 1) = 3 := by
  rw [polyL1Norm_eq_sum_range (shiftedCheb 1) 1 (shiftedCheb_natDegree_le 1)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, shiftedCheb,
    Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_zero,
    Polynomial.coeff_X_one, Polynomial.coeff_one]
  norm_num

private lemma shiftedCheb_l1_le : ∀ r : ℕ, polyL1Norm (shiftedCheb r) ≤ 7 ^ r
  | 0 => by rw [shiftedCheb_l1_0]; norm_num
  | 1 => by rw [shiftedCheb_l1_1]; norm_num
  | n + 2 => by
      have h1 := shiftedCheb_l1_le (n + 1)
      have h2 := shiftedCheb_l1_le n
      change polyL1Norm ((4 * Polynomial.X - 2) * shiftedCheb (n + 1) - shiftedCheb n) ≤ 7 ^ (n + 2)
      have hmul : (4 * Polynomial.X - 2) * shiftedCheb (n + 1) =
          Polynomial.C 4 * (Polynomial.X * shiftedCheb (n + 1)) -
            Polynomial.C 2 * shiftedCheb (n + 1) := by
        rw [show (4 : Polynomial ℝ) = Polynomial.C 4 from rfl,
          show (2 : Polynomial ℝ) = Polynomial.C 2 from rfl]
        ring
      have hstep : polyL1Norm ((4 * Polynomial.X - 2) * shiftedCheb (n + 1)) ≤
          6 * polyL1Norm (shiftedCheb (n + 1)) := by
        rw [hmul]
        calc polyL1Norm (Polynomial.C 4 * (Polynomial.X * shiftedCheb (n + 1)) -
              Polynomial.C 2 * shiftedCheb (n + 1))
            ≤ polyL1Norm (Polynomial.C 4 * (Polynomial.X * shiftedCheb (n + 1))) +
              polyL1Norm (Polynomial.C 2 * shiftedCheb (n + 1)) := polyL1Norm_sub_le _ _
          _ = |(4 : ℝ)| * polyL1Norm (shiftedCheb (n + 1)) +
              |(2 : ℝ)| * polyL1Norm (shiftedCheb (n + 1)) := by
              rw [polyL1Norm_C_mul, polyL1Norm_X_mul, polyL1Norm_C_mul]
          _ = 6 * polyL1Norm (shiftedCheb (n + 1)) := by norm_num; ring
      calc polyL1Norm ((4 * Polynomial.X - 2) * shiftedCheb (n + 1) - shiftedCheb n)
          ≤ polyL1Norm ((4 * Polynomial.X - 2) * shiftedCheb (n + 1)) +
              polyL1Norm (shiftedCheb n) := polyL1Norm_sub_le _ _
        _ ≤ 6 * polyL1Norm (shiftedCheb (n + 1)) + polyL1Norm (shiftedCheb n) := by linarith
        _ ≤ 6 * 7 ^ (n + 1) + 7 ^ n := by linarith
        _ ≤ 7 ^ (n + 2) := by
            have hnn : (0 : ℝ) ≤ 7 ^ n := by positivity
            have hpow1 : (7 : ℝ) ^ (n + 1) = 7 * 7 ^ n := by rw [pow_succ]; ring
            have hpow2 : (7 : ℝ) ^ (n + 2) = 49 * 7 ^ n := by rw [pow_succ, pow_succ]; ring
            nlinarith

private lemma polyL1Norm_sum_le {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℝ) :
    polyL1Norm (∑ i ∈ s, P i) ≤ ∑ i ∈ s, polyL1Norm (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyL1Norm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (polyL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma chebyshev_monomial_transfer (N : ℕ) (α : ℕ → ℝ) (f : ℝ → ℝ) (B M₀ : ℝ)
    (hB : 0 ≤ B) (hM₀ : 0 ≤ M₀) (hf : ContinuousOn f (Set.Icc 0 1))
    (hα : ∀ r ≤ N, |α r| ≤ B) (hmom : ∀ k ≤ N, |∫ y in (0 : ℝ)..1, y ^ k * f y| ≤ M₀) :
    let P : Polynomial ℝ := ∑ r ∈ Finset.range (N + 1), Polynomial.C (α r) * shiftedCheb r
    |∫ y in (0 : ℝ)..1, P.eval y * f y| ≤ B * 7 ^ (N + 1) * M₀ := by
  intro P
  have hPdeg : P.natDegree ≤ N := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le N, fun r hr => ?_⟩
    have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((shiftedCheb_natDegree_le r).trans hrle)
  have heval : ∀ y : ℝ, P.eval y * f y = ∑ k ∈ Finset.range (N + 1), P.coeff k * (y ^ k * f y) := by
    intro y
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [heval]
  have hint : ∀ k ∈ Finset.range (N + 1),
      IntervalIntegrable (fun y => P.coeff k * (y ^ k * f y)) MeasureTheory.volume 0 1 := by
    intro k _
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_const.mul ((continuous_pow k).continuousOn.mul hf)
  rw [intervalIntegral.integral_finsetSum hint]
  have hPl1 : polyL1Norm P ≤ B * 7 ^ (N + 1) := by
    calc polyL1Norm P
        ≤ ∑ r ∈ Finset.range (N + 1), polyL1Norm (Polynomial.C (α r) * shiftedCheb r) :=
          polyL1Norm_sum_le _ _
      _ = ∑ r ∈ Finset.range (N + 1), |α r| * polyL1Norm (shiftedCheb r) :=
          Finset.sum_congr rfl fun r _ => polyL1Norm_C_mul _ _
      _ ≤ ∑ r ∈ Finset.range (N + 1), B * 7 ^ r := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hnn : 0 ≤ polyL1Norm (shiftedCheb r) :=
            Finset.sum_nonneg fun _ _ => abs_nonneg _
          exact mul_le_mul (hα r hrle) (shiftedCheb_l1_le r) hnn hB
      _ = B * ∑ r ∈ Finset.range (N + 1), (7 : ℝ) ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ B * 7 ^ (N + 1) := by
          apply mul_le_mul_of_nonneg_left _ hB
          have hgeom : ∑ r ∈ Finset.range (N + 1), (7 : ℝ) ^ r = (7 ^ (N + 1) - 1) / 6 := by
            rw [geom_sum_eq (by norm_num : (7 : ℝ) ≠ 1)]
            ring
          rw [hgeom]
          have hpos : (0 : ℝ) ≤ 7 ^ (N + 1) := by positivity
          linarith
  calc |∑ k ∈ Finset.range (N + 1), ∫ y in (0 : ℝ)..1, P.coeff k * (y ^ k * f y)|
      ≤ ∑ k ∈ Finset.range (N + 1), |∫ y in (0 : ℝ)..1, P.coeff k * (y ^ k * f y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (N + 1), |P.coeff k| * |∫ y in (0 : ℝ)..1, y ^ k * f y| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [intervalIntegral.integral_const_mul, abs_mul]
    _ ≤ ∑ k ∈ Finset.range (N + 1), |P.coeff k| * M₀ :=
        Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hmom k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (abs_nonneg _)
    _ = polyL1Norm P * M₀ := by
        rw [← Finset.sum_mul, polyL1Norm_eq_sum_range P N hPdeg]
    _ ≤ B * 7 ^ (N + 1) * M₀ := mul_le_mul_of_nonneg_right hPl1 hM₀

private lemma abs_sin_nat_mul_le (m : ℕ) (u : ℝ) : |Real.sin ((m : ℝ) * u)| ≤ (m : ℝ) * |Real.sin u| := by
  induction m with
  | zero => simp
  | succ k ih =>
      push_cast
      rw [add_mul, one_mul, Real.sin_add]
      calc |Real.sin ((k : ℝ) * u) * Real.cos u + Real.cos ((k : ℝ) * u) * Real.sin u|
          ≤ |Real.sin ((k : ℝ) * u) * Real.cos u| + |Real.cos ((k : ℝ) * u) * Real.sin u| :=
            abs_add_le _ _
        _ = |Real.sin ((k : ℝ) * u)| * |Real.cos u| + |Real.cos ((k : ℝ) * u)| * |Real.sin u| := by
            rw [abs_mul, abs_mul]
        _ ≤ |Real.sin ((k : ℝ) * u)| * 1 + 1 * |Real.sin u| := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
        _ ≤ (k : ℝ) * |Real.sin u| + |Real.sin u| := by linarith
        _ = ((k : ℝ) + 1) * |Real.sin u| := by ring

private lemma jackson_kernel_bounds :
    ∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧
      ∀ m : ℕ, 1 ≤ m →
        c_lo * (m : ℝ) ^ 4 ≤
          (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, jacksonKernelRaw m θ * Real.sin θ ∧
        (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ ≤
          C_hi * (m : ℝ) ^ 3 := by
  refine ⟨(1 / 4 : ℝ) * (2 / Real.pi) ^ 7, (1 / 6 : ℝ) * (1 + Real.pi ^ 6),
    by positivity, by positivity, ?_⟩
  intro m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hinv_le_one : (1 : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1 (le_of_lt hm_pos)
  have hinv_lt_pi : (1 : ℝ) / (m : ℝ) < Real.pi := lt_of_le_of_lt hinv_le_one (by linarith [Real.pi_gt_three])
  have hinv_pos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hsin_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < Real.sin (θ / 2) := fun θ hθ =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsin_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ Real.sin θ := fun θ hθ =>
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hker_nn : ∀ θ : ℝ, 0 ≤ jacksonKernelRaw m θ := fun θ => by
    unfold jacksonKernelRaw
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]
    positivity
  have hker_le_m6 : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, jacksonKernelRaw m θ ≤ (m : ℝ) ^ 6 := by
    intro θ hθ
    unfold jacksonKernelRaw
    have hs : 0 < Real.sin (θ / 2) := hsin_pos θ hθ
    have hdiv : |Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)| ≤ (m : ℝ) := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
      have h1 := abs_sin_nat_mul_le m (θ / 2)
      rw [show (m : ℝ) * (θ / 2) = (m : ℝ) * θ / 2 by ring, abs_of_pos hs] at h1
      exact h1
    calc (Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 6
        = |Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)| ^ 6 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
      _ ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hdiv 6
  have hcont_on : ContinuousOn (fun θ => jacksonKernelRaw m θ) (Set.Ioo (0 : ℝ) Real.pi) := by
    unfold jacksonKernelRaw
    refine ContinuousOn.pow ?_ 6
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun θ hθ => ne_of_gt (hsin_pos θ hθ)
  have hint_raw : MeasureTheory.IntegrableOn (fun θ => jacksonKernelRaw m θ * Real.sin θ)
      (Set.Ioo (0 : ℝ) Real.pi) := by
    have hbd : MeasureTheory.IntegrableOn (fun _ : ℝ => (m : ℝ) ^ 6) (Set.Ioo (0 : ℝ) Real.pi) :=
      MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])
    refine hbd.mono' ((hcont_on.mul Real.continuous_sin.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg (hker_nn θ) (hsin_nn θ hθ))]
    calc jacksonKernelRaw m θ * Real.sin θ ≤ (m : ℝ) ^ 6 * 1 :=
          mul_le_mul (hker_le_m6 θ hθ) (Real.sin_le_one θ) (hsin_nn θ hθ) (by positivity)
      _ = (m : ℝ) ^ 6 := mul_one _
  have hint_ang : MeasureTheory.IntegrableOn (fun θ => θ * jacksonKernelRaw m θ * Real.sin θ)
      (Set.Ioo (0 : ℝ) Real.pi) := by
    have hbd : MeasureTheory.IntegrableOn (fun _ : ℝ => Real.pi * (m : ℝ) ^ 6) (Set.Ioo (0 : ℝ) Real.pi) :=
      MeasureTheory.integrableOn_const (by simp [Real.volume_Ioo])
    refine hbd.mono' (((continuous_id.continuousOn.mul hcont_on).mul Real.continuous_sin.continuousOn).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hθ.1) (hker_nn θ)) (hsin_nn θ hθ))]
    calc θ * jacksonKernelRaw m θ * Real.sin θ
        ≤ Real.pi * (m : ℝ) ^ 6 * 1 :=
          mul_le_mul (mul_le_mul (le_of_lt hθ.2) (hker_le_m6 θ hθ) (hker_nn θ) (le_of_lt Real.pi_pos))
            (Real.sin_le_one θ) (hsin_nn θ hθ) (by positivity)
      _ = Real.pi * (m : ℝ) ^ 6 := mul_one _
  refine ⟨?_, ?_⟩
  · have hsub : Set.Ioo (0 : ℝ) (1 / (m : ℝ)) ⊆ Set.Ioo (0 : ℝ) Real.pi :=
      Set.Ioo_subset_Ioo_right (le_of_lt hinv_lt_pi)
    have hlow_on : ∀ θ ∈ Set.Ioo (0 : ℝ) (1 / (m : ℝ)),
        (2 / Real.pi) ^ 7 * (m : ℝ) ^ 6 * θ ≤ jacksonKernelRaw m θ * Real.sin θ := by
      intro θ hθ
      have hθ1 : 0 < θ := hθ.1
      have hθ2 : θ < 1 / (m : ℝ) := hθ.2
      have hθ_lt : θ < Real.pi / 2 := by linarith [hinv_le_one, Real.pi_gt_three]
      have hmθ_lt : (m : ℝ) * θ / 2 ≤ Real.pi / 2 := by
        have : (m : ℝ) * θ < 1 := by rwa [lt_div_iff₀ hm_pos, mul_comm] at hθ2
        linarith [Real.pi_gt_three]
      have hsin_num : (2 / Real.pi) * ((m : ℝ) * θ / 2) ≤ Real.sin ((m : ℝ) * θ / 2) :=
        Real.mul_le_sin (by positivity) hmθ_lt
      have hsin_den : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith)
      have hs : 0 < Real.sin (θ / 2) := hsin_pos θ (hsub hθ)
      have hratio : (2 / Real.pi) * (m : ℝ) ≤ Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2) := by
        rw [le_div_iff₀ hs]
        calc (2 / Real.pi) * (m : ℝ) * Real.sin (θ / 2)
            ≤ (2 / Real.pi) * (m : ℝ) * (θ / 2) :=
              mul_le_mul_of_nonneg_left hsin_den (by positivity)
          _ = (2 / Real.pi) * ((m : ℝ) * θ / 2) := by ring
          _ ≤ Real.sin ((m : ℝ) * θ / 2) := hsin_num
      have hpow : ((2 / Real.pi) * (m : ℝ)) ^ 6 ≤ jacksonKernelRaw m θ :=
        pow_le_pow_left₀ (by positivity) hratio 6
      have hsin_th : (2 / Real.pi) * θ ≤ Real.sin θ :=
        Real.mul_le_sin (le_of_lt hθ1) (le_of_lt hθ_lt)
      calc (2 / Real.pi) ^ 7 * (m : ℝ) ^ 6 * θ
          = ((2 / Real.pi) * (m : ℝ)) ^ 6 * ((2 / Real.pi) * θ) := by ring
        _ ≤ jacksonKernelRaw m θ * Real.sin θ :=
            mul_le_mul hpow hsin_th (by positivity) (hker_nn θ)
    have hstep1 : ∫ θ in Set.Ioo (0 : ℝ) (1 / (m : ℝ)), (2 / Real.pi) ^ 7 * (m : ℝ) ^ 6 * θ ≤
        ∫ θ in Set.Ioo (0 : ℝ) (1 / (m : ℝ)), jacksonKernelRaw m θ * Real.sin θ := by
      refine MeasureTheory.setIntegral_mono_on ?_ (hint_raw.mono_set hsub) measurableSet_Ioo hlow_on
      exact (by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hstep2 : ∫ θ in Set.Ioo (0 : ℝ) (1 / (m : ℝ)), jacksonKernelRaw m θ * Real.sin θ ≤
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, jacksonKernelRaw m θ * Real.sin θ := by
      refine MeasureTheory.setIntegral_mono_set hint_raw ?_ (Filter.Eventually.of_forall fun _ h => hsub h)
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact mul_nonneg (hker_nn θ) (hsin_nn θ hθ)
    have hval : ∫ θ in Set.Ioo (0 : ℝ) (1 / (m : ℝ)), (2 / Real.pi) ^ 7 * (m : ℝ) ^ 6 * θ =
        (1 / 2) * (2 / Real.pi) ^ 7 * (m : ℝ) ^ 4 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt hinv_pos),
        intervalIntegral.integral_const_mul, integral_id]
      field_simp [ne_of_gt hm_pos]
      ring
    linarith
  · have hsplit :
        ∫ θ in Set.Ioo (0 : ℝ) Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ =
          (∫ θ in (0 : ℝ)..(1 / (m : ℝ)), θ * jacksonKernelRaw m θ * Real.sin θ) +
          (∫ θ in (1 / (m : ℝ))..Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
      have hint1 : IntervalIntegrable (fun θ => θ * jacksonKernelRaw m θ * Real.sin θ)
          MeasureTheory.volume 0 (1 / (m : ℝ)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hinv_pos)]
        exact hint_ang.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hinv_lt_pi))
      have hint2 : IntervalIntegrable (fun θ => θ * jacksonKernelRaw m θ * Real.sin θ)
          MeasureTheory.volume (1 / (m : ℝ)) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hinv_lt_pi)]
        exact hint_ang.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hinv_pos))
      exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hpart1 : ∫ θ in (0 : ℝ)..(1 / (m : ℝ)), θ * jacksonKernelRaw m θ * Real.sin θ ≤
        (1 / 3 : ℝ) * (m : ℝ) ^ 3 := by
      have hint1 : IntervalIntegrable (fun θ => θ * jacksonKernelRaw m θ * Real.sin θ)
          MeasureTheory.volume 0 (1 / (m : ℝ)) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hinv_pos)]
        exact hint_ang.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hinv_lt_pi))
      have hmono : ∫ θ in (0 : ℝ)..(1 / (m : ℝ)), θ * jacksonKernelRaw m θ * Real.sin θ ≤
          ∫ θ in (0 : ℝ)..(1 / (m : ℝ)), (m : ℝ) ^ 6 * θ ^ 2 := by
        rw [intervalIntegral.integral_of_le (le_of_lt hinv_pos),
          intervalIntegral.integral_of_le (le_of_lt hinv_pos),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_mono_on
          (hint_ang.mono_set (Set.Ioo_subset_Ioo_right (le_of_lt hinv_lt_pi)))
          ((by fun_prop : Continuous _).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
          measurableSet_Ioo fun θ hθ => ?_
        have hθ' : θ ∈ Set.Ioo (0 : ℝ) Real.pi := Set.Ioo_subset_Ioo_right (le_of_lt hinv_lt_pi) hθ
        have hθ1 : 0 < θ := hθ.1
        have hk := hker_le_m6 θ hθ'
        have hs := Real.sin_le (le_of_lt hθ1)
        calc θ * jacksonKernelRaw m θ * Real.sin θ
            ≤ θ * (m : ℝ) ^ 6 * θ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk (le_of_lt hθ1)) hs
                (hsin_nn θ hθ') (by positivity)
          _ = (m : ℝ) ^ 6 * θ ^ 2 := by ring
      have hval1 : ∫ θ in (0 : ℝ)..(1 / (m : ℝ)), (m : ℝ) ^ 6 * θ ^ 2 = (1 / 3 : ℝ) * (m : ℝ) ^ 3 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        have hmne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        rw [one_div, inv_pow]
        field_simp [hmne]
        ring
      linarith
    have hpart2 : ∫ θ in (1 / (m : ℝ))..Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ ≤
        (Real.pi ^ 6 / 3) * (m : ℝ) ^ 3 := by
      have hmono : ∫ θ in (1 / (m : ℝ))..Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ ≤
          ∫ θ in (1 / (m : ℝ))..Real.pi, Real.pi ^ 6 * θ ^ (-4 : ℤ) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hinv_lt_pi),
          intervalIntegral.integral_of_le (le_of_lt hinv_lt_pi),
          MeasureTheory.integral_Ioc_eq_integral_Ioo,
          MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hint_rhs : MeasureTheory.IntegrableOn (fun θ : ℝ => Real.pi ^ 6 * θ ^ (-4 : ℤ))
            (Set.Ioo (1 / (m : ℝ)) Real.pi) := by
          refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioo_subset_Icc_self
          refine continuousOn_const.mul ?_
          exact continuousOn_id.zpow₀ (-4) fun θ hθ => Or.inl (ne_of_gt (lt_of_lt_of_le hinv_pos hθ.1))
        refine MeasureTheory.setIntegral_mono_on
          (hint_ang.mono_set (Set.Ioo_subset_Ioo_left (le_of_lt hinv_pos)))
          hint_rhs measurableSet_Ioo fun θ hθ => ?_
        have hθ_pos : 0 < θ := lt_trans hinv_pos hθ.1
        have hθ' : θ ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hθ_pos, hθ.2⟩
        have hsin_den : θ / Real.pi ≤ Real.sin (θ / 2) := by
          have h1 := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith [hθ.2] : θ / 2 ≤ Real.pi / 2)
          have h2 : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
          linarith
        have hs : 0 < Real.sin (θ / 2) := hsin_pos θ hθ'
        have hdiv : |Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)| ≤ Real.pi / θ := by
          rw [abs_div, abs_of_pos hs, div_le_div_iff₀ hs hθ_pos]
          calc |Real.sin ((m : ℝ) * θ / 2)| * θ ≤ 1 * θ :=
                mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt hθ_pos)
            _ = Real.pi * (θ / Real.pi) := by field_simp [ne_of_gt Real.pi_pos]
            _ ≤ Real.pi * Real.sin (θ / 2) := mul_le_mul_of_nonneg_left hsin_den (le_of_lt Real.pi_pos)
        have hk : jacksonKernelRaw m θ ≤ (Real.pi / θ) ^ 6 := by
          unfold jacksonKernelRaw
          calc (Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 6
              = |Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)| ^ 6 := by
                rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
            _ ≤ (Real.pi / θ) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hdiv 6
        have hs_le : Real.sin θ ≤ θ := Real.sin_le (le_of_lt hθ_pos)
        calc θ * jacksonKernelRaw m θ * Real.sin θ
            ≤ θ * (Real.pi / θ) ^ 6 * θ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk (le_of_lt hθ_pos)) hs_le
                (hsin_nn θ hθ') (by positivity)
          _ = Real.pi ^ 6 * θ ^ (-4 : ℤ) := by
              rw [zpow_neg, zpow_ofNat]
              field_simp [ne_of_gt hθ_pos]
      have hval2 : ∫ θ in (1 / (m : ℝ))..Real.pi, Real.pi ^ 6 * θ ^ (-4 : ℤ) =
          Real.pi ^ 6 * (((m : ℝ) ^ 3 - Real.pi ^ (-3 : ℤ)) / 3) := by
        rw [intervalIntegral.integral_const_mul, integral_zpow]
        · have h1 : (1 / (m : ℝ)) ^ (-3 : ℤ) = (m : ℝ) ^ 3 := by
            rw [zpow_neg, zpow_ofNat, one_div, inv_pow, inv_inv]
          rw [show (-4 : ℤ) + 1 = (-3 : ℤ) by norm_num, h1]
          norm_num
          ring
        · right
          refine ⟨by norm_num, ?_⟩
          rw [Set.uIcc_of_le (le_of_lt hinv_lt_pi)]
          intro h0
          linarith [h0.1]
      have hpi_pos : (0 : ℝ) < Real.pi ^ (-3 : ℤ) := by positivity
      have hpi6_pos : (0 : ℝ) < Real.pi ^ 6 := by positivity
      nlinarith
    linarith

/-- Target 11 (§7.1, Lemmas 6.1 & 6.2): Gershgorin strict diagonal dominance of the scaled
rational-tail matrix `tailMatrixScaledC` on `Re(r) > -a_min / 2` with explicit uniform lower
bound `a_min³ / 4` on `Re(r) ≥ -a_min / 4`, constant-tail corner derivative vanishing and
moment-map substitution `y = e^{-hx}`, shifted Chebyshev `ℓ¹` bound `‖T_r*‖_{ℓ¹} ≤ 7^r` with
monomial-moment transfer, and two-sided 6th-power Jackson kernel normalization and angular
moment bounds. -/
theorem t11_minimax_gershgorin_corner_and_chebyshev_jackson :
    (∀ (amin aStar δ : ℝ) (r : ℂ),
      0 < amin → amin ≤ aStar → 0 ≤ δ →
      Matrix.det (tailMatrixC aStar δ r) =
        ((2 * δ + 2 * aStar : ℝ) : ℂ) *
          ((r + ((2 * δ + 5 * aStar : ℝ) : ℂ)) * (2 * r + ((2 * δ + 3 * aStar : ℝ) : ℂ)) -
            ((4 * aStar ^ 2 : ℝ) : ℂ)) -
          ((4 * aStar ^ 3 : ℝ) : ℂ) ∧
      (-(amin / 2) < r.re →
        (∀ i : Fin 3,
          (∑ j ∈ Finset.univ.erase i, ‖tailMatrixScaledC aStar δ r i j‖) <
            ‖tailMatrixScaledC aStar δ r i i‖) ∧
        Matrix.det (tailMatrixC aStar δ r) ≠ 0) ∧
      (-(amin / 4) ≤ r.re →
        amin ^ 3 / 4 ≤ ‖Matrix.det (tailMatrixC aStar δ r)‖)) ∧
    (∀ (a : ℝ → ℝ) (T aStar : ℝ) (s : ℕ),
      ContDiffAt ℝ s a T →
      (∀ t : ℝ, T ≤ t → a t = aStar) →
      ∀ k : ℕ, 1 ≤ k → k ≤ s → iteratedDeriv k a T = 0) ∧
    (∀ (w : ℝ → ℝ) (C c h : ℝ), 0 < c → 0 < h →
      ContinuousOn w (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |w x| ≤ C * Real.exp (-(c * x))) →
      (∀ y ∈ Set.Ioo (0 : ℝ) 1, |w (-(1 / h) * Real.log y)| ≤ C * y ^ (c / h)) ∧
      (∀ k : ℕ,
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ k * w (-(1 / h) * Real.log y) =
          h * laplaceReal w (((k : ℝ) + 1) * h))) ∧
    (polyL1Norm (shiftedCheb 0) = 1 ∧
      polyL1Norm (shiftedCheb 1) = 3 ∧
      (∀ r : ℕ, polyL1Norm (shiftedCheb r) ≤ 7 ^ r) ∧
      (∀ (N : ℕ) (α : ℕ → ℝ) (f : ℝ → ℝ) (B M₀ : ℝ),
        0 ≤ B → 0 ≤ M₀ →
        ContinuousOn f (Set.Icc 0 1) →
        (∀ r ≤ N, |α r| ≤ B) →
        (∀ k ≤ N, |∫ y in (0 : ℝ)..1, y ^ k * f y| ≤ M₀) →
        let P : Polynomial ℝ :=
          ∑ r ∈ Finset.range (N + 1), Polynomial.C (α r) * shiftedCheb r
        |∫ y in (0 : ℝ)..1, P.eval y * f y| ≤ B * 7 ^ (N + 1) * M₀)) ∧
    (∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧
      ∀ m : ℕ, 1 ≤ m →
        c_lo * (m : ℝ) ^ 4 ≤
          (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, jacksonKernelRaw m θ * Real.sin θ ∧
        (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, θ * jacksonKernelRaw m θ * Real.sin θ ≤
          C_hi * (m : ℝ) ^ 3) := by
  refine ⟨fun amin aStar δ r hamin ha hδ =>
      ⟨tailMatrixC_det_formula aStar δ r,
        tailMatrixScaledC_dom amin aStar δ r hamin ha hδ,
        tailMatrixC_det_lower_bound amin aStar δ r hamin ha hδ⟩,
    corner_iteratedDeriv_zero,
    moment_map_substitution,
    ⟨shiftedCheb_l1_0, shiftedCheb_l1_1, shiftedCheb_l1_le, chebyshev_monomial_transfer⟩,
    jackson_kernel_bounds⟩

end TwoLocusContrasts
