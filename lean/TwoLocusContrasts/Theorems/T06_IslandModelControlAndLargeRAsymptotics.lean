-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix
open MeasureTheory Filter

private lemma hasDerivAt_neg_mul (r x : ℝ) :
    HasDerivAt (fun u : ℝ => -(r * u)) (-r) x := by
  have heq : (fun u : ℝ => -(r * u)) = (fun u : ℝ => (-r) * u) := by ext u; ring
  rw [heq]
  simpa using (hasDerivAt_id x).const_mul (-r)

private lemma tendsto_exp_neg_mul_atTop (r : ℝ) (hr : 0 < r) :
    Tendsto (fun x : ℝ => Real.exp (-(r * x))) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => r * x) atTop atTop :=
    tendsto_id.const_mul_atTop hr
  have h2 : Tendsto (fun x : ℝ => -(r * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

private lemma integrableOn_exp_neg_mul (a r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.exp (-(r * x))) (Set.Ioi a) volume := by
  have h : IntegrableOn (fun x : ℝ => Real.exp (-r * x)) (Set.Ioi a) volume :=
    integrableOn_exp_mul_Ioi (by linarith) a
  exact h.congr_fun (fun x _ => by ring_nf) measurableSet_Ioi

private lemma integrableOn_const_mul_exp_neg (a r K : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => K * Real.exp (-(r * x))) (Set.Ioi a) volume :=
  (integrableOn_exp_neg_mul a r hr).const_mul K

private lemma integrableOn_exp_neg_mul_const (a r K : ℝ) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => Real.exp (-(r * x)) * K) (Set.Ioi a) volume :=
  (integrableOn_exp_neg_mul a r hr).mul_const K

private lemma integral_exp_Ioi_tail (a r : ℝ) (hr : 0 < r) :
    ∫ x in Set.Ioi a, Real.exp (-(r * x)) = Real.exp (-(r * a)) / r := by
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun u : ℝ => -(Real.exp (-(r * u)) / r)) (Real.exp (-(r * x))) x := by
    intro x _
    have h2 := ((hasDerivAt_neg_mul r x).exp.div_const r).neg
    convert h2 using 1
    field_simp [ne_of_gt hr]
  have htend : Tendsto (fun x : ℝ => -(Real.exp (-(r * x)) / r)) atTop (nhds 0) := by
    have h := ((tendsto_exp_neg_mul_atTop r hr).div_const r).neg
    simpa using h
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul a r hr) htend
  simpa using h

private lemma integrableOn_x_mul_exp_neg (a r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-(r * x))) (Set.Ioi a) volume := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hdom := integrableOn_const_mul_exp_neg a (r / 2) (2 / r) (by linarith)
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_trans ha (le_of_lt (Set.mem_Ioi.mp hx))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx0, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (-(r * x)) = Real.exp (-(r / 2 * x)) * Real.exp (-(r / 2 * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
  have h1 : r / 2 * x ≤ Real.exp (r / 2 * x) := by linarith [Real.add_one_le_exp (r / 2 * x)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  have h2 : (2 / r) * (r / 2 * x) ≤ (2 / r) * Real.exp (r / 2 * x) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hcancel : (2 / r) * (r / 2 * x) = x := by field_simp [hrne]
  linarith

private lemma integral_mul_exp_Ioi_tail (a r : ℝ) (ha : 0 ≤ a) (hr : 0 < r) :
    ∫ x in Set.Ioi a, x * Real.exp (-(r * x)) = (a / r + 1 / r ^ 2) * Real.exp (-(r * a)) := by
  let F : ℝ → ℝ := fun x => -((x / r + 1 / r ^ 2) * Real.exp (-(r * x)))
  have hrne : r ≠ 0 := ne_of_gt hr
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt F (x * Real.exp (-(r * x))) x := by
    intro x _
    have hlin : HasDerivAt (fun u : ℝ => u / r + 1 / r ^ 2) (1 / r) x := by
      simpa using ((hasDerivAt_id x).div_const r).add_const (1 / r ^ 2)
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(r * u))) (Real.exp (-(r * x)) * (-r)) x :=
      (hasDerivAt_neg_mul r x).exp
    have hmul := (hlin.mul hexp).neg
    convert hmul using 1
    field_simp [hrne]
    ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-(r * x))) atTop (nhds 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := h0.comp (tendsto_id.const_mul_atTop hr)
      have hdiv : Tendsto (fun x : ℝ => ((r * x) ^ 1 * Real.exp (-(r * x))) / r) atTop (nhds 0) := by
        simpa using hcomp.div_const r
      refine hdiv.congr (fun x => ?_)
      rw [pow_one]
      field_simp [hrne]
    have h2 := tendsto_exp_neg_mul_atTop r hr
    have hsum : Tendsto (fun x : ℝ => (1 / r) * (x * Real.exp (-(r * x))) +
        (1 / r ^ 2) * Real.exp (-(r * x))) atTop (nhds 0) := by
      have ha' := h1.const_mul (1 / r)
      have hb' := h2.const_mul (1 / r ^ 2)
      have hab := ha'.add hb'
      simpa using hab
    have hneg : Tendsto (fun x : ℝ => -((1 / r) * (x * Real.exp (-(r * x))) +
        (1 / r ^ 2) * Real.exp (-(r * x)))) atTop (nhds 0) := by
      simpa using hsum.neg
    refine hneg.congr (fun x => ?_)
    dsimp [F]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_x_mul_exp_neg a r ha hr) htend
  simpa [F] using h

private lemma integrableOn_exp_mul_H {H : ℝ → ℝ} {C c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hH_cont : ContinuousOn H (Set.Ici 0))
    (hH_bdd : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C * Real.exp (-(c * x))) :
    IntegrableOn (fun x => Real.exp (-(r * x)) * H x) (Set.Ioi 0) volume := by
  have hdom := integrableOn_const_mul_exp_neg 0 (r + c) |C| (by linarith)
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (-(r * x)) * H x)
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by fun_prop)).mul
      (hH_cont.mono (fun x hx => le_of_lt hx))
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hH_bdd x hx0
  have h2 : C * Real.exp (-(c * x)) ≤ |C| * Real.exp (-(c * x)) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Real.exp_pos _))
  calc Real.exp (-(r * x)) * |H x|
      ≤ Real.exp (-(r * x)) * (|C| * Real.exp (-(c * x))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (le_of_lt (Real.exp_pos _))
    _ = |C| * Real.exp (-((r + c) * x)) := by
        rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf

private lemma watson_asymptotics (H : ℝ → ℝ) (C c : ℝ) (hc : 0 < c)
    (hH_cont : ContinuousOn H (Set.Ici 0))
    (hH_bdd : ∀ x : ℝ, 0 ≤ x → |H x| ≤ C * Real.exp (-(c * x))) :
    Tendsto (laplaceReal H) atTop (nhds 0) ∧
    Tendsto (fun r => r * laplaceReal H r) atTop (nhds (H 0)) ∧
    (∀ H' : ℝ, HasDerivWithinAt H H' (Set.Ici 0) 0 →
      Tendsto (fun r => r ^ 2 * (laplaceReal H r - H 0 / r)) atTop (nhds H')) := by
  have hH_ub : ∀ x : ℝ, 0 ≤ x → |H x| ≤ |C| := by
    intro x hx
    calc |H x| ≤ C * Real.exp (-(c * x)) := hH_bdd x hx
      _ ≤ |C| * Real.exp (-(c * x)) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Real.exp_pos _))
      _ ≤ |C| * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
        exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = |C| := mul_one _
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: laplaceReal H r → 0
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨|C| / ε + 1, fun r hr => ?_⟩
    have hr_pos : 0 < r := by
      have : 0 ≤ |C| / ε := div_nonneg (abs_nonneg C) (le_of_lt hε)
      linarith
    rw [Real.dist_eq, sub_zero]
    have hint_dom := integrableOn_const_mul_exp_neg 0 (r + c) |C| (by linarith)
    have hle : |laplaceReal H r| ≤ ∫ x in Set.Ioi (0 : ℝ), |C| * Real.exp (-((r + c) * x)) := by
      unfold laplaceReal
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (integrableOn_exp_mul_H hc hr_pos hH_cont hH_bdd).norm hint_dom
        measurableSet_Ioi (fun x hx => ?_)
      have hx0 : 0 ≤ x := le_of_lt hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(r * x)) * |H x|
          ≤ Real.exp (-(r * x)) * (|C| * Real.exp (-(c * x))) :=
            mul_le_mul_of_nonneg_left ((hH_bdd x hx0).trans
              (mul_le_mul_of_nonneg_right (le_abs_self C) (le_of_lt (Real.exp_pos _))))
              (le_of_lt (Real.exp_pos _))
        _ = |C| * Real.exp (-((r + c) * x)) := by
            rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
    have hval : ∫ x in Set.Ioi (0 : ℝ), |C| * Real.exp (-((r + c) * x)) = |C| / (r + c) := by
      rw [integral_const_mul, integral_exp_Ioi_tail 0 (r + c) (by linarith)]
      simp [div_eq_mul_inv]
    rw [hval] at hle
    have hlt : |C| / (r + c) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have h1 : |C| / ε * ε < (r + c) * ε :=
        mul_lt_mul_of_pos_right (by linarith) hε
      rw [div_mul_cancel₀ _ (ne_of_gt hε)] at h1
      linarith
    linarith
  · -- Part 2: r * laplaceReal H r → H 0
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont0 : ContinuousWithinAt H (Set.Ici 0) 0 := hH_cont 0 Set.self_mem_Ici
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hcont0 (ε / 2) (by linarith)
    let M : ℝ := |C| + |H 0| + 1
    have hM_pos : 0 < M := by positivity
    let R : ℝ := max 1 ((Real.log (2 * M / ε) + 1) / δ)
    refine ⟨R, fun r hr => ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hr)
    have hint1 := integrableOn_exp_mul_H hc hr_pos hH_cont hH_bdd
    have hint2 := integrableOn_exp_neg_mul_const 0 r (H 0) hr_pos
    have h1 : r * laplaceReal H r - H 0 =
        r * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (H x - H 0) := by
      have hsub : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (H x - H 0) =
          laplaceReal H r - (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x))) * H 0 := by
        have heq : (fun x => Real.exp (-(r * x)) * (H x - H 0)) =
            (fun x => Real.exp (-(r * x)) * H x - Real.exp (-(r * x)) * H 0) := by
          ext x; ring
        rw [heq, integral_sub hint1 hint2, integral_mul_const]
        rfl
      rw [hsub, integral_exp_Ioi_tail 0 r hr_pos]
      simp only [mul_zero, neg_zero, Real.exp_zero]
      field_simp [ne_of_gt hr_pos]
    rw [Real.dist_eq, h1, abs_mul, abs_of_pos hr_pos]
    have hint_diff : IntegrableOn (fun x => Real.exp (-(r * x)) * (H x - H 0)) (Set.Ioi 0) volume := by
      have heq : (fun x => Real.exp (-(r * x)) * (H x - H 0)) =
          (fun x => Real.exp (-(r * x)) * H x - Real.exp (-(r * x)) * H 0) := by
        ext x; ring
      rw [heq]; exact hint1.sub hint2
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 δ ∪ Set.Ioi δ :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hδ_pos)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := Set.Ioc_disjoint_Ioi_same
    have hint_norm : IntegrableOn (fun x => Real.exp (-(r * x)) * |H x - H 0|) (Set.Ioi 0) volume := by
      refine IntegrableOn.congr_fun hint_diff.norm (fun x _ => ?_) measurableSet_Ioi
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle1 : |∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (H x - H 0)| ≤
        (∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |H x - H 0|) +
        (∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |H x - H 0|) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-(r * x)) * (H x - H 0)‖ =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * |H x - H 0| := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq, hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_norm.mono_set Set.Ioc_subset_Ioi_self)
        (hint_norm.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos))),
        integral_Ioc_eq_integral_Ioo]
    have hpart1 : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |H x - H 0| ≤
        (ε / 2) * (1 / r) := by
      have hint_e : IntegrableOn (fun x => Real.exp (-(r * x)) * (ε / 2)) (Set.Ioo 0 δ) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hmono : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |H x - H 0| ≤
          ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * (ε / 2) := by
        refine setIntegral_mono_on (hint_norm.mono_set Set.Ioo_subset_Ioi_self) hint_e
          measurableSet_Ioo (fun x hx => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        have hdist : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
        have := hδ_bound (le_of_lt hx.1) hdist
        rw [Real.dist_eq] at this; exact le_of_lt this
      have hfull : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * (ε / 2) ≤
          (ε / 2) * (1 / r) := by
        have hint_full := integrableOn_exp_neg_mul_const 0 r (ε / 2) hr_pos
        have hle_set : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * (ε / 2) ≤
            ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (ε / 2) := by
          refine setIntegral_mono_set hint_full ?_ Set.Ioo_subset_Ioi_self.eventuallyLE
          exact Eventually.of_forall (fun x => mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith))
        have hrhs : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (ε / 2) = (ε / 2) * (1 / r) := by
          rw [integral_mul_const, integral_exp_Ioi_tail 0 r hr_pos]
          simp only [mul_zero, neg_zero, Real.exp_zero]; ring
        linarith
      exact hmono.trans hfull
    have hpart2 : ∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |H x - H 0| ≤
        M * (Real.exp (-(r * δ)) / r) := by
      have hint_m := integrableOn_const_mul_exp_neg δ r M hr_pos
      have hmono : ∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |H x - H 0| ≤
          ∫ x in Set.Ioi δ, M * Real.exp (-(r * x)) := by
        refine setIntegral_mono_on (hint_norm.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos)))
          hint_m measurableSet_Ioi (fun x hx => ?_)
        have hx0 : 0 ≤ x := le_of_lt (lt_trans hδ_pos hx)
        have htri : |H x - H 0| ≤ M := by
          have h1 := abs_sub (H x) (H 0)
          have h2 := hH_ub x hx0
          dsimp [M]; linarith
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right htri (le_of_lt (Real.exp_pos _))
      rw [integral_const_mul, integral_exp_Ioi_tail δ r hr_pos] at hmono
      exact hmono
    have hexp_small : M * Real.exp (-(r * δ)) < ε / 2 := by
      have harg : Real.log (2 * M / ε) < r * δ := by
        have hr2 : (Real.log (2 * M / ε) + 1) / δ ≤ r := le_trans (le_max_right _ _) hr
        have := (div_le_iff₀ hδ_pos).mp hr2
        linarith
      have hexp : 2 * M / ε < Real.exp (r * δ) := by
        rw [← Real.exp_log (by positivity : 0 < 2 * M / ε)]
        exact Real.exp_lt_exp.mpr harg
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hmul := mul_lt_mul_of_pos_right hexp (show (0 : ℝ) < ε / 2 by linarith)
      have hsimp : (2 * M / ε) * (ε / 2) = M := by field_simp [ne_of_gt hε]
      linarith
    have hr_mul : r * ((ε / 2) * (1 / r) + M * (Real.exp (-(r * δ)) / r)) =
        ε / 2 + M * Real.exp (-(r * δ)) := by
      field_simp [ne_of_gt hr_pos]
    calc r * |∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (H x - H 0)|
        ≤ r * ((ε / 2) * (1 / r) + M * (Real.exp (-(r * δ)) / r)) :=
          mul_le_mul_of_nonneg_left (hle1.trans (add_le_add hpart1 hpart2)) (le_of_lt hr_pos)
      _ = ε / 2 + M * Real.exp (-(r * δ)) := hr_mul
      _ < ε := by linarith
  · -- Part 3: r^2 * (laplaceReal H r - H 0 / r) → H'
    intro H' hderiv
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hderiv
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := hslope (ε / 2) (by linarith)
    let M : ℝ := |C| + |H 0| + |H'| + 1
    have hM_pos : 0 < M := by positivity
    let K : ℝ := M * (2 + δ) * (2 / δ)
    have hK_pos : 0 < K := by positivity
    let R : ℝ := max 1 (2 * (Real.log (2 * K / ε) + 1) / δ)
    refine ⟨R, fun r hr => ?_⟩
    have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
    have hr_pos : 0 < r := by linarith
    have hrne : r ≠ 0 := ne_of_gt hr_pos
    let rem : ℝ → ℝ := fun x => H x - H 0 - H' * x
    have hint1 := integrableOn_exp_mul_H hc hr_pos hH_cont hH_bdd
    have hint2 := integrableOn_exp_neg_mul_const 0 r (H 0) hr_pos
    have hint3 : IntegrableOn (fun x => Real.exp (-(r * x)) * (H' * x)) (Set.Ioi 0) volume := by
      have hx : IntegrableOn (fun x => H' * (x * Real.exp (-(r * x)))) (Set.Ioi 0) volume :=
        (integrableOn_x_mul_exp_neg 0 r le_rfl hr_pos).const_mul H'
      exact IntegrableOn.congr_fun hx (fun x _ => by ring) measurableSet_Ioi
    have hint12 : IntegrableOn (fun x => Real.exp (-(r * x)) * H x - Real.exp (-(r * x)) * H 0)
        (Set.Ioi 0) volume := hint1.sub hint2
    have hint_rem : IntegrableOn (fun x => Real.exp (-(r * x)) * rem x) (Set.Ioi 0) volume := by
      have heq : (fun x => Real.exp (-(r * x)) * rem x) =
          (fun x => (Real.exp (-(r * x)) * H x - Real.exp (-(r * x)) * H 0) -
            Real.exp (-(r * x)) * (H' * x)) := by
        ext x; dsimp [rem]; ring
      rw [heq]; exact hint12.sub hint3
    have hrew : r ^ 2 * (laplaceReal H r - H 0 / r) - H' =
        r ^ 2 * ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * rem x := by
      have heq : (fun x => Real.exp (-(r * x)) * rem x) =
          (fun x => (Real.exp (-(r * x)) * H x - Real.exp (-(r * x)) * H 0) -
            Real.exp (-(r * x)) * (H' * x)) := by
        ext x; dsimp [rem]; ring
      rw [heq, integral_sub hint12 hint3, integral_sub hint1 hint2]
      have hI2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * H 0 = H 0 / r := by
        rw [integral_mul_const, integral_exp_Ioi_tail 0 r hr_pos]
        simp [div_eq_mul_inv, mul_comm]
      have hI3 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * (H' * x) = H' / r ^ 2 := by
        have : (fun x => Real.exp (-(r * x)) * (H' * x)) =
            (fun x => H' * (x * Real.exp (-(r * x)))) := by ext x; ring
        rw [this, integral_const_mul, integral_mul_exp_Ioi_tail 0 r le_rfl hr_pos]
        simp [div_eq_mul_inv]
      rw [hI2, hI3]
      change r ^ 2 * (laplaceReal H r - H 0 / r) - H' =
        r ^ 2 * (laplaceReal H r - H 0 / r - H' / r ^ 2)
      field_simp [hrne]
    rw [Real.dist_eq, hrew, abs_mul, abs_of_pos (by positivity : 0 < r ^ 2)]
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 δ ∪ Set.Ioi δ :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hδ_pos)).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) δ) (Set.Ioi δ) := Set.Ioc_disjoint_Ioi_same
    have hint_norm : IntegrableOn (fun x => Real.exp (-(r * x)) * |rem x|) (Set.Ioi 0) volume := by
      refine IntegrableOn.congr_fun hint_rem.norm (fun x _ => ?_) measurableSet_Ioi
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hle1 : |∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * rem x| ≤
        (∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |rem x|) +
        (∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |rem x|) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-(r * x)) * rem x‖ =
          ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * |rem x| := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [heq, hsplit, setIntegral_union hdisj measurableSet_Ioi
        (hint_norm.mono_set Set.Ioc_subset_Ioi_self)
        (hint_norm.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos))),
        integral_Ioc_eq_integral_Ioo]
    have hpart1 : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |rem x| ≤
        (ε / 2) * (1 / r ^ 2) := by
      have hint_e : IntegrableOn (fun x => (ε / 2) * (x * Real.exp (-(r * x)))) (Set.Ioo 0 δ) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hmono : ∫ x in Set.Ioo (0 : ℝ) δ, Real.exp (-(r * x)) * |rem x| ≤
          ∫ x in Set.Ioo (0 : ℝ) δ, (ε / 2) * (x * Real.exp (-(r * x))) := by
        refine setIntegral_mono_on (hint_norm.mono_set Set.Ioo_subset_Ioi_self) hint_e
          measurableSet_Ioo (fun x hx => ?_)
        have hmem : x ∈ Set.Ici (0 : ℝ) \ {0} := ⟨le_of_lt hx.1, ne_of_gt hx.1⟩
        have hdist : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; exact hx.2
        have hsb := hδ_bound hmem hdist
        rw [Real.dist_eq, slope_def_field, sub_zero] at hsb
        have hrem_le : |rem x| ≤ (ε / 2) * x := by
          have hdiv : |rem x| / x = |(H x - H 0) / x - H'| := by
            have h1 : |rem x| / |x| = |rem x / x| := (abs_div (rem x) x).symm
            rw [abs_of_pos hx.1] at h1
            rw [h1]; congr 1; dsimp [rem]; field_simp [ne_of_gt hx.1]
          rw [← div_le_iff₀ hx.1, hdiv]
          exact le_of_lt hsb
        have hmul := mul_le_mul_of_nonneg_left hrem_le (le_of_lt (Real.exp_pos (-(r * x))))
        linarith
      have hfull : ∫ x in Set.Ioo (0 : ℝ) δ, (ε / 2) * (x * Real.exp (-(r * x))) ≤
          (ε / 2) * (1 / r ^ 2) := by
        have hint_full := (integrableOn_x_mul_exp_neg 0 r le_rfl hr_pos).const_mul (ε / 2)
        have hle_set : ∫ x in Set.Ioo (0 : ℝ) δ, (ε / 2) * (x * Real.exp (-(r * x))) ≤
            ∫ x in Set.Ioi (0 : ℝ), (ε / 2) * (x * Real.exp (-(r * x))) := by
          refine setIntegral_mono_set hint_full ?_ Set.Ioo_subset_Ioi_self.eventuallyLE
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (by linarith) (mul_nonneg (le_of_lt hx) (le_of_lt (Real.exp_pos _)))
        have hrhs : ∫ x in Set.Ioi (0 : ℝ), (ε / 2) * (x * Real.exp (-(r * x))) =
            (ε / 2) * (1 / r ^ 2) := by
          rw [integral_const_mul, integral_mul_exp_Ioi_tail 0 r le_rfl hr_pos]
          simp only [zero_div, zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]
        linarith
      exact hmono.trans hfull
    have hpart2 : ∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |rem x| ≤
        M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ)) := by
      have hint_e1 := integrableOn_const_mul_exp_neg δ r M hr_pos
      have hint_e2 := (integrableOn_x_mul_exp_neg δ r (le_of_lt hδ_pos) hr_pos).const_mul M
      have hmono : ∫ x in Set.Ioi δ, Real.exp (-(r * x)) * |rem x| ≤
          ∫ x in Set.Ioi δ, (M * Real.exp (-(r * x)) + M * (x * Real.exp (-(r * x)))) := by
        refine setIntegral_mono_on (hint_norm.mono_set (Set.Ioi_subset_Ioi (le_of_lt hδ_pos)))
          (hint_e1.add hint_e2) measurableSet_Ioi (fun x hx => ?_)
        have hx0 : 0 ≤ x := le_of_lt (lt_trans hδ_pos hx)
        have htri : |rem x| ≤ M * (1 + x) := by
          dsimp [rem, M]
          have h1 : |H x - H 0 - H' * x| ≤ |H x - H 0| + |H' * x| := abs_sub _ _
          have h2 : |H x - H 0| ≤ |H x| + |H 0| := abs_sub _ _
          have h3 : |H x| ≤ |C| := hH_ub x hx0
          have h4 : |H' * x| = |H'| * x := by rw [abs_mul, abs_of_nonneg hx0]
          nlinarith [abs_nonneg C, abs_nonneg (H 0), abs_nonneg H']
        have hmul := mul_le_mul_of_nonneg_left htri (le_of_lt (Real.exp_pos (-(r * x))))
        linarith
      rw [integral_add hint_e1 hint_e2, integral_const_mul, integral_const_mul,
        integral_exp_Ioi_tail δ r hr_pos, integral_mul_exp_Ioi_tail δ r (le_of_lt hδ_pos) hr_pos] at hmono
      have hring : M * (Real.exp (-(r * δ)) / r) + M * ((δ / r + 1 / r ^ 2) * Real.exp (-(r * δ))) =
          M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ)) := by ring
      linarith
    have hrem_tail : r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ))) < ε / 2 := by
      have hpoly : r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2)) = M * (r + r * δ + 1) := by
        field_simp [hrne]
      have hbound1 : M * (r + r * δ + 1) ≤ M * (2 + δ) * r := by
        nlinarith [hM_pos, hr1, hδ_pos]
      have hexp_split : Real.exp (-(r * δ)) = Real.exp (-(r * δ / 2)) * Real.exp (-(r * δ / 2)) := by
        rw [← Real.exp_add]; ring_nf
      have hrexp : r * Real.exp (-(r * δ / 2)) ≤ 2 / δ := by
        have h1 : r * δ / 2 ≤ Real.exp (r * δ / 2) := by linarith [Real.add_one_le_exp (r * δ / 2)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        have h2 : (2 / δ) * (r * δ / 2) ≤ (2 / δ) * Real.exp (r * δ / 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hcancel : (2 / δ) * (r * δ / 2) = r := by field_simp [ne_of_gt hδ_pos]
        linarith
      have hbound2 : r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ))) ≤
          K * Real.exp (-(r * δ / 2)) := by
        calc r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ)))
            = (r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2))) * Real.exp (-(r * δ)) := by ring
          _ ≤ (M * (2 + δ) * r) * Real.exp (-(r * δ)) :=
              mul_le_mul_of_nonneg_right (by rw [hpoly]; exact hbound1) (le_of_lt (Real.exp_pos _))
          _ = M * (2 + δ) * (r * Real.exp (-(r * δ / 2))) * Real.exp (-(r * δ / 2)) := by
              rw [hexp_split]; ring
          _ ≤ M * (2 + δ) * (2 / δ) * Real.exp (-(r * δ / 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
              exact mul_le_mul_of_nonneg_left hrexp (by positivity)
          _ = K * Real.exp (-(r * δ / 2)) := rfl
      have hKsmall : K * Real.exp (-(r * δ / 2)) < ε / 2 := by
        have harg : Real.log (2 * K / ε) < r * δ / 2 := by
          have hr2 : 2 * (Real.log (2 * K / ε) + 1) / δ ≤ r := le_trans (le_max_right _ _) hr
          have := (div_le_iff₀ hδ_pos).mp hr2
          linarith
        have hexp : 2 * K / ε < Real.exp (r * δ / 2) := by
          rw [← Real.exp_log (by positivity : 0 < 2 * K / ε)]
          exact Real.exp_lt_exp.mpr harg
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have hmul := mul_lt_mul_of_pos_right hexp (show (0 : ℝ) < ε / 2 by linarith)
        have hsimp : (2 * K / ε) * (ε / 2) = K := by field_simp [ne_of_gt hε]
        linarith
      linarith
    have hr1_eq : r ^ 2 * ((ε / 2) * (1 / r ^ 2)) = ε / 2 := by field_simp [hrne]
    calc r ^ 2 * |∫ x in Set.Ioi (0 : ℝ), Real.exp (-(r * x)) * rem x|
        ≤ r ^ 2 * ((ε / 2) * (1 / r ^ 2) +
            M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ))) :=
          mul_le_mul_of_nonneg_left (hle1.trans (add_le_add hpart1 hpart2)) (by positivity)
      _ = r ^ 2 * ((ε / 2) * (1 / r ^ 2)) +
            r ^ 2 * (M * (1 / r + δ / r + 1 / r ^ 2) * Real.exp (-(r * δ))) := by ring
      _ < ε := by linarith

/-- Target 06 (§§7.1, 7.3 & large-`r` Watson expansion): Panmictic infinite-recombination
vanishing `lim_{r→∞} V₂(r) = 0`, exact `r⁻¹` and `r⁻²` Laplace asymptotics for continuous
exponentially decaying delay densities, strict positive infinite-recombination asymptote
`1 / (16 M²)` in the symmetric two-deme island misspecification control, and the exact
single-diploid ratio benchmark `4.8`. -/
theorem t06_panmictic_vanishing_vs_island_asymptote :
    (∀ (H : ℝ → ℝ) (C c : ℝ), 0 < c →
      ContinuousOn H (Set.Ici 0) →
      (∀ x : ℝ, 0 ≤ x → |H x| ≤ C * Real.exp (-(c * x))) →
      Filter.Tendsto (laplaceReal H) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun r => r * laplaceReal H r) Filter.atTop (nhds (H 0)) ∧
      (∀ H' : ℝ, HasDerivWithinAt H H' (Set.Ici 0) 0 →
        Filter.Tendsto (fun r => r ^ 2 * (laplaceReal H r - H 0 / r))
          Filter.atTop (nhds H'))) ∧
    (∀ M : ℝ, 0 < M →
      let μ_w : ℝ := 2
      let μ_b : ℝ := 2 + 1 / (2 * M)
      let μ_bar : ℝ := (μ_w + μ_b) / 2
      ((μ_w - μ_bar) ^ 2 + (μ_b - μ_bar) ^ 2) / 2 = 1 / (16 * M ^ 2) ∧
      0 < 1 / (16 * M ^ 2)) ∧
    (1 / (16 * (1 / 10 : ℝ) ^ 2) = 25 / 4 ∧
      1 / (16 * (1 / 2 : ℝ) ^ 2) = 1 / 4 ∧
      1 / (16 * (2 : ℝ) ^ 2) = 1 / 64 ∧
      1 / (16 * (20 : ℝ) ^ 2) = 1 / 6400) ∧
    ((4 / 5 : ℝ) + 2 * 2 = 24 / 5) := by
  refine ⟨watson_asymptotics, ?_, ?_, by norm_num⟩
  · intro M hM
    refine ⟨?_, by positivity⟩
    field_simp [ne_of_gt hM]
    ring
  · norm_num

end TwoLocusContrasts
