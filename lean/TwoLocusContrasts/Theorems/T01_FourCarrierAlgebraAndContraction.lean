-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private lemma mat_identities :
    matS * matSInv = 1 ∧ matSInv * matS = 1 ∧
    matS * matK * matSInv = -matD ∧
    matS * matC * matSInv = matB ∧
    matS.mulVec vecE2 = vecE2 ∧
    matK.mulVec vecOne = 0 ∧
    matC.mulVec vecOne = ![-2, -2, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matS, matSInv, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matS, matSInv, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matS, matK, matSInv, matD, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [matS, matC, matSInv, matB, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      norm_num [matS, vecE2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      norm_num [matK, vecOne, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;>
      norm_num [matC, vecOne, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matB_properties :
    matB.mulVec vecQ = -vecQ ∧
    (∀ i j : Fin 3, i ≠ j → 0 ≤ matB i j) ∧
    (∀ lam : ℝ,
      Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - matB) =
        (lam + 1) * (lam + 3) * (lam + 6)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      norm_num [matB, vecQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [matB]
  · intro lam
    simp [Matrix.det_fin_three, matB]
    ring

private lemma cov_source_reduction (a κ δ r t : ℝ) (M : Fin 3 → ℝ → ℝ) (m : ℝ → ℝ)
    (hm : HasDerivAt m ((a + δ) * m t - κ) t)
    (hM : ∀ i : Fin 3,
      HasDerivAt (M i)
        (-(∑ j : Fin 3, (a * matC i j + r * matK i j - (if i = j then 2 * δ else 0)) * M j t) -
          2 * κ * m t) t) :
    let V : Fin 3 → ℝ → ℝ := fun i s => M i s - (m s) ^ 2
    let W : Fin 3 → ℝ → ℝ := fun i s => ∑ j : Fin 3, matS i j * V j s
    (∀ i : Fin 3,
      HasDerivAt (V i)
        (-(∑ j : Fin 3, (a * matC i j + r * matK i j - (if i = j then 2 * δ else 0)) * V j t) -
          a * (m t) ^ 2 * vecE2 i) t) ∧
    (∀ i : Fin 3,
      HasDerivAt (W i)
        (-(∑ j : Fin 3, (a * matB i j - r * matD i j - (if i = j then 2 * δ else 0)) * W j t) -
          a * (m t) ^ 2 * vecE2 i) t) := by
  intro V W
  have hm2 : HasDerivAt (fun s => (m s) ^ 2) (2 * m t * ((a + δ) * m t - κ)) t := by
    have h := hm.pow 2
    convert h using 1
    ring
  have hV : ∀ i : Fin 3,
      HasDerivAt (V i)
        (-(∑ j : Fin 3, (a * matC i j + r * matK i j - (if i = j then 2 * δ else 0)) * V j t) -
          a * (m t) ^ 2 * vecE2 i) t := by
    intro i
    have hsub := (hM i).sub hm2
    convert hsub using 1
    fin_cases i <;> simp [Fin.sum_univ_three, matC, matK, vecE2, V] <;> ring
  refine ⟨hV, ?_⟩
  intro i
  have hsum : HasDerivAt (fun s => ∑ j : Fin 3, matS i j * V j s)
      (∑ j : Fin 3, matS i j *
        (-(∑ k : Fin 3, (a * matC j k + r * matK j k - (if j = k then 2 * δ else 0)) * V k t) -
          a * (m t) ^ 2 * vecE2 j)) t := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hV j).const_mul (matS i j))
    exact this
  convert hsum using 1
  fin_cases i <;>
    simp [Fin.sum_univ_three, matS, matC, matK, matB, matD, vecE2, W] <;> ring

private lemma const_resolvent (r : ℝ) (hr : 0 ≤ r) :
    0 < 2 * r ^ 2 + 13 * r + 9 ∧
    let W : Fin 3 → ℝ := fun i => (![2, 1, r + 5] : Fin 3 → ℝ) i / (2 * r ^ 2 + 13 * r + 9)
    let V : Fin 3 → ℝ := fun i => (![2, 3, r + 9] : Fin 3 → ℝ) i / (2 * r ^ 2 + 13 * r + 9)
    (r • matD - matB).mulVec W = vecE2 ∧ matSInv.mulVec W = V := by
  have hpos : 0 < 2 * r ^ 2 + 13 * r + 9 := by nlinarith
  have hne : 2 * r ^ 2 + 13 * r + 9 ≠ 0 := ne_of_gt hpos
  refine ⟨hpos, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matD, matB, vecE2] <;>
      field_simp [hne] <;> ring
  · ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, matSInv] <;>
      field_simp [hne] <;> ring

private lemma residual_mean_lower_bound (a κ δ m : ℝ → ℝ)
    (amin amax kmin kmax dmin dmax B : ℝ)
    (_ha_cont : ContinuousOn a (Set.Ici 0)) (_hκ_cont : ContinuousOn κ (Set.Ici 0))
    (_hδ_cont : ContinuousOn δ (Set.Ici 0)) (hm_cont : ContinuousOn m (Set.Ici 0))
    (ha : IsBoundedPos a amin amax) (hκ : IsBoundedPos κ kmin kmax)
    (hdmin : 0 ≤ dmin) (hδ : ∀ t : ℝ, 0 ≤ t → dmin ≤ δ t ∧ δ t ≤ dmax)
    (hode : SatisfiesMeanODE a κ δ m)
    (hm_bdd : ∀ t : ℝ, 0 ≤ t → |m t| ≤ B) :
    ∀ t : ℝ, 0 ≤ t → kmin / (amax + dmax) ≤ m t := by
  obtain ⟨hamin_pos, hamin_le, ha_bnd⟩ := ha
  obtain ⟨hkmin_pos, hkmin_le, hκ_bnd⟩ := hκ
  have hdmax_nn : 0 ≤ dmax := le_trans hdmin ((hδ 0 le_rfl).1.trans (hδ 0 le_rfl).2)
  have had_pos : 0 < amax + dmax := by linarith
  set L : ℝ := kmin / (amax + dmax)
  have hL_mul : (amax + dmax) * L = kmin := mul_div_cancel₀ kmin (ne_of_gt had_pos)
  intro t₀ ht₀
  by_contra hlt
  push Not at hlt
  set g : ℝ → ℝ := fun t => Real.exp (-(amin * (t - t₀))) * (L - m t)
  have hg_pos0 : 0 < g t₀ := by
    simp only [g, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul]
    linarith
  have hg_cont : ContinuousOn g (Set.Ici t₀) := by
    refine ContinuousOn.mul ?_ (continuousOn_const.sub (hm_cont.mono (fun t ht => le_trans ht₀ ht)))
    exact Continuous.continuousOn (by fun_prop)
  have hg_deriv : ∀ t : ℝ, t₀ ≤ t →
      HasDerivAt g
        (Real.exp (-(amin * (t - t₀))) *
          ((-amin) * (L - m t) + (κ t - (a t + δ t) * m t))) t := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans ht₀ ht
    have h1 : HasDerivAt (fun u => Real.exp (-(amin * (u - t₀))))
        (Real.exp (-(amin * (t - t₀))) * (-amin)) t := by
      have hlin : HasDerivAt (fun u => -(amin * (u - t₀))) (-amin) t := by
        have h0 : HasDerivAt (fun u : ℝ => u - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
        have h1 : HasDerivAt (fun u : ℝ => amin * (u - t₀)) (amin * 1) t := h0.const_mul amin
        have h2 : HasDerivAt (fun u : ℝ => -(amin * (u - t₀))) (-(amin * 1)) t := h1.neg
        simpa using h2
      exact hlin.exp
    have h2 : HasDerivAt (fun u => L - m u) (-((a t + δ t) * m t - κ t)) t :=
      (hode t ht0).const_sub L
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hg_nonneg_deriv : ∀ t : ℝ, t₀ ≤ t → m t ≤ L →
      0 ≤ Real.exp (-(amin * (t - t₀))) * ((-amin) * (L - m t) + (κ t - (a t + δ t) * m t)) := by
    intro t ht hmt
    have ht0 : 0 ≤ t := le_trans ht₀ ht
    have ha_t := ha_bnd t ht0
    have hκ_t := hκ_bnd t ht0
    have hδ_t := hδ t ht0
    have hinner : 0 ≤ (-amin) * (L - m t) + (κ t - (a t + δ t) * m t) := by
      have h1 : (a t + δ t) * L ≤ (amax + dmax) * L := by
        have hL_nn : 0 ≤ L := div_nonneg (le_of_lt hkmin_pos) (le_of_lt had_pos)
        exact mul_le_mul_of_nonneg_right (by linarith) hL_nn
      have h2 : amin * (L - m t) ≤ (a t + δ t) * (L - m t) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hinner
  have hg_ge : ∀ T : ℝ, t₀ ≤ T → g t₀ ≤ g T := by
    intro T hT
    by_cases hE : ∃ t ∈ Set.Icc t₀ T, L ≤ m t
    · let E : Set ℝ := {t ∈ Set.Icc t₀ T | L ≤ m t}
      have hE_closed : IsClosed E := by
        have hsub : Set.Icc t₀ T ⊆ Set.Ici 0 := fun t ht => le_trans ht₀ ht.1
        have hcont_Icc : ContinuousOn m (Set.Icc t₀ T) := hm_cont.mono hsub
        have hcl : IsClosed {t ∈ Set.Icc t₀ T | m t ∈ Set.Ici L} :=
          hcont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        simpa [E] using hcl
      have hE_compact : IsCompact E := isCompact_Icc.of_isClosed_subset hE_closed (fun _ h => h.1)
      obtain ⟨tStar, htStar_mem, htStar_least⟩ := hE_compact.exists_isLeast hE
      have hle_on : ∀ t ∈ Set.Icc t₀ tStar, m t ≤ L := by
        intro t ht
        by_cases hteq : t = tStar
        · subst hteq
          by_contra hgt
          push Not at hgt
          have ht0_lt : t₀ < t := lt_of_le_of_ne htStar_mem.1.1 (by
            rintro rfl; linarith [htStar_mem.2])
          have hcont_sub : ContinuousOn m (Set.Icc t₀ t) :=
            hm_cont.mono (fun u hu => le_trans ht₀ hu.1)
          have hmem : L ∈ Set.Icc (m t₀) (m t) := ⟨le_of_lt hlt, le_of_lt hgt⟩
          obtain ⟨u, huIcc, hmu⟩ := intermediate_value_Icc (le_of_lt ht0_lt) hcont_sub hmem
          have hu_in_E : u ∈ E := ⟨⟨huIcc.1, le_trans huIcc.2 htStar_mem.1.2⟩, le_of_eq hmu.symm⟩
          have hu_ge : t ≤ u := htStar_least hu_in_E
          have hu_eq : u = t := le_antisymm huIcc.2 hu_ge
          rw [hu_eq] at hmu; linarith
        · have ht_lt : t < tStar := lt_of_le_of_ne ht.2 hteq
          by_contra hgt
          push Not at hgt
          have : t ∈ E := ⟨⟨ht.1, le_trans ht.2 htStar_mem.1.2⟩, le_of_lt hgt⟩
          linarith [htStar_least this]
      have hmono : MonotoneOn g (Set.Icc t₀ tStar) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ tStar)
          (hg_cont.mono (fun t ht => ht.1))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hg_deriv t (le_of_lt ht.1)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t (le_of_lt ht.1)).deriv]
        exact hg_nonneg_deriv t (le_of_lt ht.1) (hle_on t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
      have hgt0_le : g t₀ ≤ g tStar := hmono ⟨le_rfl, htStar_mem.1.1⟩ ⟨htStar_mem.1.1, le_rfl⟩ htStar_mem.1.1
      have hgtStar_le0 : g tStar ≤ 0 := by
        refine mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) ?_
        linarith [htStar_mem.2]
      linarith
    · push Not at hE
      have hmono : MonotoneOn g (Set.Icc t₀ T) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc t₀ T)
          (hg_cont.mono (fun t ht => ht.1))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact (hg_deriv t (le_of_lt ht.1)).differentiableAt.differentiableWithinAt) ?_
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t (le_of_lt ht.1)).deriv]
        exact hg_nonneg_deriv t (le_of_lt ht.1) (le_of_lt (hE t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
      exact hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  -- Choose T large enough to contradict |m T| ≤ B
  set M : ℝ := |L| + |B| + 1
  have hM_pos : 0 < M := by positivity
  set Δ : ℝ := max 0 (Real.log (M / g t₀) + 1) / amin
  have hΔ_nn : 0 ≤ Δ := div_nonneg (le_max_left _ _) (le_of_lt hamin_pos)
  set T : ℝ := t₀ + Δ
  have hT_ge : t₀ ≤ T := by linarith
  have hT0 : 0 ≤ T := le_trans ht₀ hT_ge
  have hstep := hg_ge T hT_ge
  have hexp_mul : Real.exp (amin * (T - t₀)) * g T = L - m T := by
    simp only [g]
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
    simp
  have hlb : Real.exp (amin * (T - t₀)) * g t₀ ≤ L - m T := by
    rw [← hexp_mul]
    exact mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos _))
  have harg : Real.log (M / g t₀) < amin * (T - t₀) := by
    have hcalc : amin * (T - t₀) = max 0 (Real.log (M / g t₀) + 1) := by
      simp only [T, add_sub_cancel_left, Δ]
      exact mul_div_cancel₀ _ (ne_of_gt hamin_pos)
    rw [hcalc]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hexp_gt : M / g t₀ < Real.exp (amin * (T - t₀)) := by
    rw [← Real.exp_log (div_pos hM_pos hg_pos0)]
    exact Real.exp_lt_exp.mpr harg
  have hM_lt : M < Real.exp (amin * (T - t₀)) * g t₀ := by
    have := mul_lt_mul_of_pos_right hexp_gt hg_pos0
    rwa [div_mul_cancel₀ _ (ne_of_gt hg_pos0)] at this
  have hB : |m T| ≤ B := hm_bdd T hT0
  have hLm : L - m T ≤ |L| + |B| := by
    have h1 : L ≤ |L| := le_abs_self L
    have h2 : -m T ≤ |m T| := neg_le_abs (m T)
    have h3 : B ≤ |B| := le_abs_self B
    linarith
  linarith

/-- Target 01 (§§2.1–2.2): Four-carrier triangular difference transform `S K S⁻¹ = -D`,
`B = S C S⁻¹`, Metzler positivity, survival eigenvector `B q = -q`, exact eigenvalues
`{-1, -3, -6}`, covariance source isolation in state 2, constant-rate exact rational
resolvent `(2, 3, r + 9) / (2 r² + 13 r + 9)`, weighted contraction factors `(1/2, 4/5, 2/3)`
with exponential weight stability on `(0, a_min / 4)`, and uniform positive lower bound on
the residual mean `m(t)`. -/
theorem t01_four_carrier_transform_resolvent_and_contraction :
    (matS * matSInv = 1 ∧ matSInv * matS = 1 ∧
      matS * matK * matSInv = -matD ∧
      matS * matC * matSInv = matB ∧
      matS.mulVec vecE2 = vecE2 ∧
      matK.mulVec vecOne = 0 ∧
      matC.mulVec vecOne = ![-2, -2, -1]) ∧
    (matB.mulVec vecQ = -vecQ ∧
      (∀ i j : Fin 3, i ≠ j → 0 ≤ matB i j) ∧
      (∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - matB) =
          (lam + 1) * (lam + 3) * (lam + 6))) ∧
    (∀ (a κ δ r t : ℝ) (M : Fin 3 → ℝ → ℝ) (m : ℝ → ℝ),
      HasDerivAt m ((a + δ) * m t - κ) t →
      (∀ i : Fin 3,
        HasDerivAt (M i)
          (-(∑ j : Fin 3, (a * matC i j + r * matK i j - (if i = j then 2 * δ else 0)) * M j t) -
            2 * κ * m t) t) →
      let V : Fin 3 → ℝ → ℝ := fun i s => M i s - (m s) ^ 2
      let W : Fin 3 → ℝ → ℝ := fun i s => ∑ j : Fin 3, matS i j * V j s
      (∀ i : Fin 3,
        HasDerivAt (V i)
          (-(∑ j : Fin 3, (a * matC i j + r * matK i j - (if i = j then 2 * δ else 0)) * V j t) -
            a * (m t) ^ 2 * vecE2 i) t) ∧
      (∀ i : Fin 3,
        HasDerivAt (W i)
          (-(∑ j : Fin 3, (a * matB i j - r * matD i j - (if i = j then 2 * δ else 0)) * W j t) -
            a * (m t) ^ 2 * vecE2 i) t)) ∧
    (∀ r : ℝ, 0 ≤ r →
      0 < 2 * r ^ 2 + 13 * r + 9 ∧
      let W : Fin 3 → ℝ := fun i => (![2, 1, r + 5] : Fin 3 → ℝ) i / (2 * r ^ 2 + 13 * r + 9)
      let V : Fin 3 → ℝ := fun i => (![2, 3, r + 9] : Fin 3 → ℝ) i / (2 * r ^ 2 + 13 * r + 9)
      (r • matD - matB).mulVec W = vecE2 ∧ matSInv.mulVec W = V) ∧
    (∀ amin c : ℝ, 0 < amin → 0 < c → c < amin / 4 →
      (1 / 2 : ℝ) < 1 ∧ 4 / (5 - c / amin) < 1 ∧ 2 / (3 - 2 * c / amin) < 1) ∧
    (∀ (a κ δ m : ℝ → ℝ) (amin amax kmin kmax dmin dmax B : ℝ),
      ContinuousOn a (Set.Ici 0) → ContinuousOn κ (Set.Ici 0) →
      ContinuousOn δ (Set.Ici 0) → ContinuousOn m (Set.Ici 0) →
      IsBoundedPos a amin amax → IsBoundedPos κ kmin kmax →
      0 ≤ dmin → (∀ t : ℝ, 0 ≤ t → dmin ≤ δ t ∧ δ t ≤ dmax) →
      SatisfiesMeanODE a κ δ m →
      (∀ t : ℝ, 0 ≤ t → |m t| ≤ B) →
      ∀ t : ℝ, 0 ≤ t → kmin / (amax + dmax) ≤ m t) := by
  refine ⟨mat_identities, matB_properties, cov_source_reduction, const_resolvent, ?_,
    residual_mean_lower_bound⟩
  intro amin c hamin hc hlt
  have hq : c / amin < 1 / 4 := (div_lt_iff₀ hamin).mpr (by linarith)
  have hq2 : 2 * c / amin < 1 / 2 := by
    rw [mul_div_assoc]; linarith
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [div_lt_one (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

end TwoLocusContrasts
