-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private noncomputable def rPlus : ℝ := (-13 + Real.sqrt 97) / 4
private noncomputable def rMinus : ℝ := (-13 - Real.sqrt 97) / 4

private noncomputable def constRateW : Fin 3 → ℝ → ℝ → ℝ
  | ⟨0, _⟩, _, x => 2 * (Real.exp (rPlus * x) - Real.exp (rMinus * x)) / Real.sqrt 97
  | ⟨1, _⟩, _, x => (Real.exp (rPlus * x) - Real.exp (rMinus * x)) / Real.sqrt 97
  | ⟨2, _⟩, _, x =>
      ((rPlus + 5) * Real.exp (rPlus * x) - (rMinus + 5) * Real.exp (rMinus * x)) / Real.sqrt 97

private lemma sqrt97_pos : 0 < Real.sqrt 97 := by positivity
private lemma sqrt97_ne : Real.sqrt 97 ≠ 0 := ne_of_gt sqrt97_pos
private lemma sqrt97_sq : Real.sqrt 97 ^ 2 = 97 := Real.sq_sqrt (by norm_num)

private lemma rPlus_quad : 2 * rPlus ^ 2 + 13 * rPlus + 9 = 0 := by
  unfold rPlus
  have h := sqrt97_sq
  nlinarith

private lemma rMinus_quad : 2 * rMinus ^ 2 + 13 * rMinus + 9 = 0 := by
  unfold rMinus
  have h := sqrt97_sq
  nlinarith

private lemma constRateW_continuous (i : Fin 3) :
    Continuous (fun p : ℝ × ℝ => constRateW i p.1 p.2) := by
  fin_cases i <;> simp [constRateW] <;> fun_prop

private lemma hasDerivAt_exp_linear (r x t k s : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (r * (x + k * (t - u))))
      (Real.exp (r * (x + k * (t - s))) * (-(r * k))) s := by
  have hlin : HasDerivAt (fun u : ℝ => r * (x + k * (t - u))) (-(r * k)) s := by
    have h0 : HasDerivAt (fun u : ℝ => t - u) (-1) s := (hasDerivAt_id s).const_sub t
    have h1 : HasDerivAt (fun u : ℝ => k * (t - u)) (k * (-1)) s := h0.const_mul k
    have h2 : HasDerivAt (fun u : ℝ => x + k * (t - u)) (0 + k * (-1)) s :=
      (hasDerivAt_const s x).add h1
    have h3 : HasDerivAt (fun u : ℝ => r * (x + k * (t - u))) (r * (0 + k * (-1))) s :=
      h2.const_mul r
    convert h3 using 1
    ring
  exact hlin.exp

private lemma constRateW_inward :
    SatisfiesInwardTransport (fun _ => 1) (fun _ => 0) constRateW := by
  intro i t x _ _
  have hsq : Real.sqrt 97 ≠ 0 := sqrt97_ne
  have hrp : 2 * rPlus ^ 2 + 13 * rPlus + 9 = 0 := rPlus_quad
  have hrm : 2 * rMinus ^ 2 + 13 * rMinus + 9 = 0 := rMinus_quad
  fin_cases i
  · -- i = 0, speed 0
    change constRateW 0 t x = constRateW 0 0 (x + speedVal 0 * t) +
      ∫ s in (0 : ℝ)..t,
        (2 * (0 : ℝ) * constRateW 0 s (x + speedVal 0 * (t - s)) -
          1 * (∑ j : Fin 3, matB 0 j * constRateW j s (x + speedVal 0 * (t - s))))
    have hzero : ∀ s : ℝ,
        2 * (0 : ℝ) * constRateW 0 s (x + speedVal 0 * (t - s)) -
          1 * (∑ j : Fin 3, matB 0 j * constRateW j s (x + speedVal 0 * (t - s))) = 0 := by
      intro s
      have hB00 : matB 0 0 = -2 := rfl
      have hB01 : matB 0 1 = 4 := rfl
      have hB02 : matB 0 2 = 0 := rfl
      simp only [Fin.sum_univ_three, hB00, hB01, hB02, constRateW]
      ring
    simp only [hzero, intervalIntegral.integral_zero, add_zero]
    have hsp0 : speedVal 0 = 0 := rfl
    simp [hsp0, constRateW]
  · -- i = 1, speed 1
    change constRateW 1 t x = constRateW 1 0 (x + speedVal 1 * t) +
      ∫ s in (0 : ℝ)..t,
        (2 * (0 : ℝ) * constRateW 1 s (x + speedVal 1 * (t - s)) -
          1 * (∑ j : Fin 3, matB 1 j * constRateW j s (x + speedVal 1 * (t - s))))
    let g : ℝ → ℝ := fun s => constRateW 1 s (x + 1 * (t - s))
    have hderiv : ∀ s : ℝ,
        HasDerivAt g
          (2 * (0 : ℝ) * constRateW 1 s (x + speedVal 1 * (t - s)) -
            1 * (∑ j : Fin 3, matB 1 j * constRateW j s (x + speedVal 1 * (t - s)))) s := by
      intro s
      have h1 := hasDerivAt_exp_linear rPlus x t 1 s
      have h2 := hasDerivAt_exp_linear rMinus x t 1 s
      have hg : HasDerivAt g
          ((Real.exp (rPlus * (x + 1 * (t - s))) * (-(rPlus * 1)) -
            Real.exp (rMinus * (x + 1 * (t - s))) * (-(rMinus * 1))) / Real.sqrt 97) s :=
        (h1.sub h2).div_const (Real.sqrt 97)
      convert hg using 1
      have hsp1 : speedVal 1 = 1 := rfl
      have hB10 : matB 1 0 = 0 := rfl
      have hB11 : matB 1 1 = -5 := rfl
      have hB12 : matB 1 2 = 1 := rfl
      simp only [Fin.sum_univ_three, hsp1, hB10, hB11, hB12, constRateW]
      ring
    have hint : IntervalIntegrable
        (fun s => 2 * (0 : ℝ) * constRateW 1 s (x + speedVal 1 * (t - s)) -
          1 * (∑ j : Fin 3, matB 1 j * constRateW j s (x + speedVal 1 * (t - s))))
        MeasureTheory.volume 0 t := by
      apply Continuous.intervalIntegrable
      simp only [Fin.sum_univ_three, matB, constRateW, speedVal]
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint
    have hg0 : g 0 = constRateW 1 0 (x + speedVal 1 * t) := by
      have hsp1 : speedVal 1 = 1 := rfl
      simp [g, hsp1]
    have hgt : g t = constRateW 1 t x := by simp [g]
    linarith
  · -- i = 2, speed 2
    change constRateW 2 t x = constRateW 2 0 (x + speedVal 2 * t) +
      ∫ s in (0 : ℝ)..t,
        (2 * (0 : ℝ) * constRateW 2 s (x + speedVal 2 * (t - s)) -
          1 * (∑ j : Fin 3, matB 2 j * constRateW j s (x + speedVal 2 * (t - s))))
    let g : ℝ → ℝ := fun s => constRateW 2 s (x + 2 * (t - s))
    have hderiv : ∀ s : ℝ,
        HasDerivAt g
          (2 * (0 : ℝ) * constRateW 2 s (x + speedVal 2 * (t - s)) -
            1 * (∑ j : Fin 3, matB 2 j * constRateW j s (x + speedVal 2 * (t - s)))) s := by
      intro s
      have h1 := (hasDerivAt_exp_linear rPlus x t 2 s).const_mul (rPlus + 5)
      have h2 := (hasDerivAt_exp_linear rMinus x t 2 s).const_mul (rMinus + 5)
      have hg : HasDerivAt g
          (((rPlus + 5) * (Real.exp (rPlus * (x + 2 * (t - s))) * (-(rPlus * 2))) -
            (rMinus + 5) * (Real.exp (rMinus * (x + 2 * (t - s))) * (-(rMinus * 2)))) /
              Real.sqrt 97) s :=
        (h1.sub h2).div_const (Real.sqrt 97)
      convert hg using 1
      have hsp2 : speedVal 2 = 2 := rfl
      have hB20 : matB 2 0 = 1 := rfl
      have hB21 : matB 2 1 = 4 := rfl
      have hB22 : matB 2 2 = -3 := rfl
      simp only [Fin.sum_univ_three, hsp2, hB20, hB21, hB22, constRateW]
      set ep := Real.exp (rPlus * (x + 2 * (t - s)))
      set em := Real.exp (rMinus * (x + 2 * (t - s)))
      field_simp [hsq]
      linear_combination ep * hrp - em * hrm
    have hint : IntervalIntegrable
        (fun s => 2 * (0 : ℝ) * constRateW 2 s (x + speedVal 2 * (t - s)) -
          1 * (∑ j : Fin 3, matB 2 j * constRateW j s (x + speedVal 2 * (t - s))))
        MeasureTheory.volume 0 t := by
      apply Continuous.intervalIntegrable
      simp only [Fin.sum_univ_three, matB, constRateW, speedVal]
      fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) hint
    have hg0 : g 0 = constRateW 2 0 (x + speedVal 2 * t) := by
      have hsp2 : speedVal 2 = 2 := rfl
      simp [g, hsp2]
    have hgt : g t = constRateW 2 t x := by simp [g]
    linarith

/-- Non-vacuity witness: all core predicates (`IsBoundedPos`, `SatisfiesMeanODE`,
`SatisfiesInwardTransport`, `SatisfiesBoundaryTrace`, `SatisfiesGaugeTransport`,
`SatisfiesSMCKnownODE`, `SatisfiesLVSystem`) are inhabited by explicit closed-form
real-analytic solutions without axioms. -/
theorem nv_transport_and_ode_witnesses :
    IsBoundedPos (fun _ => 1) 1 1 ∧
    SatisfiesMeanODE (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 1) ∧
    (∃ w : Fin 3 → ℝ → ℝ → ℝ,
      (∀ i : Fin 3, Continuous (fun p : ℝ × ℝ => w i p.1 p.2)) ∧
      SatisfiesInwardTransport (fun _ => 1) (fun _ => 0) w ∧
      SatisfiesGaugeTransport (fun _ => 1) w ∧
      SatisfiesBoundaryTrace (fun _ => 1) (fun _ => 1) w) ∧
    SatisfiesSMCKnownODE 1 0 (fun s => Real.exp (-s)) (fun s => Real.exp (-s)) (fun s => Real.exp s) ∧
    SatisfiesLVSystem (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, le_rfl, fun _ _ => ⟨le_rfl, le_rfl⟩⟩
  · intro t _
    simpa using hasDerivAt_const t (1 : ℝ)
  · refine ⟨constRateW, constRateW_continuous, constRateW_inward, ?_, ?_⟩
    · intro i t x ht hx
      have h := constRateW_inward i t x ht hx
      simpa [sub_eq_add_neg] using h
    · intro t _
      refine ⟨by simp [constRateW], by simp [constRateW], ?_⟩
      simp only [constRateW, mul_zero, Real.exp_zero, mul_one, one_pow]
      have hsq : Real.sqrt 97 ≠ 0 := sqrt97_ne
      unfold rPlus rMinus
      field_simp [hsq]
      ring
  · intro s _
    constructor
    · have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-s) * -1) s :=
        (hasDerivAt_id s).neg.exp
      convert h using 1
      simp [Real.exp_neg, div_eq_mul_inv]
    · have h : HasDerivAt (fun x : ℝ => Real.exp x) (Real.exp s) s := by
        simpa using (hasDerivAt_id s).exp
      convert h using 1
      dsimp only
      rw [Real.exp_neg]
      have he : Real.exp s ≠ 0 := Real.exp_ne_zero s
      field_simp [he]
  · intro t
    exact ⟨by simpa using hasDerivAt_const t (1 : ℝ), by simpa using hasDerivAt_const t (1 : ℝ)⟩

end TwoLocusContrasts
