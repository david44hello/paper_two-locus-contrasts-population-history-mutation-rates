-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic
public import TwoLocusContrasts.Theorems.T07_SMCKnownClockUniquenessAndConservedOrbit

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

private lemma t08_exact_integral :
    2 * ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1)) = 6 / 5 := by
  let f : ℝ → ℝ := fun t => Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1))
  let F : ℝ → ℝ := fun t => Real.exp (-(2 * t)) * (-(6 / 5) * Real.sin t - (8 / 5) * Real.cos t + 1)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * t))) t := by
      have hlin : HasDerivAt (fun s => -(2 * s)) (-2) t := by
        convert ((hasDerivAt_id' t).const_mul (2 : ℝ)).fun_neg using 1; ring
      convert hlin.exp using 1; ring
    have h2 : HasDerivAt (fun s => -(6 / 5) * Real.sin s - (8 / 5) * Real.cos s + 1)
        (-(6 / 5) * Real.cos t + (8 / 5) * Real.sin t) t := by
      have ha := (Real.hasDerivAt_sin t).const_mul (-(6 / 5 : ℝ))
      have hb := (Real.hasDerivAt_cos t).const_mul (8 / 5 : ℝ)
      have hc := (ha.fun_sub hb).fun_add (hasDerivAt_const t (1 : ℝ))
      convert hc using 1; ring
    have hprod := h1.fun_mul h2
    convert hprod using 1
    dsimp only [f]
    ring
  have hf_int : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hdom0 : MeasureTheory.IntegrableOn (fun t : ℝ => (8 : ℝ) * Real.exp ((-2 : ℝ) * t))
        (Set.Ioi (0 : ℝ)) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul 8
    have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => (8 : ℝ) * Real.exp (-(2 * t)))
        (Set.Ioi (0 : ℝ)) :=
      hdom0.congr_fun (fun t _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
    have hcont : Continuous f := by fun_prop
    refine hdom.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hbd : |4 * Real.sin t + 2 * (Real.cos t - 1)| ≤ 8 := by
      rw [abs_le]
      have h1 := abs_le.mp hsin
      have h2 := abs_le.mp hcos
      constructor <;> linarith
    calc Real.exp (-(2 * t)) * |4 * Real.sin t + 2 * (Real.cos t - 1)|
        ≤ Real.exp (-(2 * t)) * 8 := mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
      _ = 8 * Real.exp (-(2 * t)) := mul_comm _ _
  have htend_int : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) Filter.atTop
      (nhds (∫ t in Set.Ioi (0 : ℝ), f t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hf_int Filter.tendsto_id
  have hftc : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, f t = F T - F 0 := fun T => by
    have hcont : Continuous f := by fun_prop
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
      (hcont.intervalIntegrable 0 T)
  have hF0 : F 0 = -(3 / 5) := by simp [F]; norm_num
  have htend_F : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun T : ℝ => (4 : ℝ) * Real.exp ((-2 : ℝ) * T)) Filter.atTop (nhds 0) := by
      have hlin : Filter.Tendsto (fun T : ℝ => (-2 : ℝ) * T) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) Filter.tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (4 : ℝ)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards with T
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_le.mp (Real.abs_sin_le_one T)
    have h2 := abs_le.mp (Real.abs_cos_le_one T)
    have hbd : |-(6 / 5) * Real.sin T - (8 / 5) * Real.cos T + 1| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    have heq : Real.exp (-(2 * T)) = Real.exp ((-2 : ℝ) * T) := by congr 1; ring
    rw [heq]
    calc Real.exp ((-2 : ℝ) * T) * |-(6 / 5) * Real.sin T - (8 / 5) * Real.cos T + 1|
        ≤ Real.exp ((-2 : ℝ) * T) * 4 := mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
      _ = 4 * Real.exp ((-2 : ℝ) * T) := mul_comm _ _
  have htend_val : Filter.Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) Filter.atTop (nhds (3 / 5)) := by
    have hsub : Filter.Tendsto (fun T : ℝ => F T - F 0) Filter.atTop (nhds (0 - -(3 / 5))) := by
      rw [hF0]; exact htend_F.sub tendsto_const_nhds
    have hnorm : (0 : ℝ) - -(3 / 5) = 3 / 5 := by norm_num
    rw [hnorm] at hsub
    exact hsub.congr (fun T => (hftc T).symm)
  have hint_eq : ∫ t in Set.Ioi (0 : ℝ), f t = 3 / 5 :=
    tendsto_nhds_unique htend_int htend_val
  dsimp only [f] at hint_eq
  linarith

private lemma t08_exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp (1 : ℝ) := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma t08_phi_nonneg (u : ℝ) : 0 ≤ u + Real.exp (-u) - 1 := by
  linarith [Real.add_one_le_exp (-u)]

private lemma t08_phi_lower_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) :
    u ^ 2 / 4 ≤ u + Real.exp (-u) - 1 := by
  let h : ℝ → ℝ := fun x => x + Real.exp (-x) - 1 - x ^ 2 / 4
  let h' : ℝ → ℝ := fun x => 1 - Real.exp (-x) - x / 2
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
    have h1 := ((hasDerivAt_id' x).fun_add (hasDerivAt_id' x).fun_neg.exp).fun_sub
      (hasDerivAt_const x (1 : ℝ))
    have h2 : HasDerivAt (fun s => s ^ 2 / 4) (x / 2) x := by
      have hp := ((hasDerivAt_pow 2 x).div_const (4 : ℝ))
      convert hp using 1; ring
    convert h1.fun_sub h2 using 1
    dsimp only [h']; ring
  have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (Real.exp (-x) - 1 / 2) x := fun x => by
    have h1 := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x).fun_neg.exp
    have h2 := (hasDerivAt_id' x).div_const (2 : ℝ)
    convert h1.fun_sub h2 using 1; ring
  have hh'_mono : MonotoneOn h' (Set.Iic (1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _)
      (fun x _ => (hh'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hh'_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hh'_deriv x).deriv]
    have hx' : x ≤ 1 / 2 := by rw [interior_Iic] at hx; exact le_of_lt hx
    have hle : Real.exp (1 / 2 : ℝ) ≤ 2 := t08_exp_half_le_two
    have hexp_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have hinv : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      rw [Real.exp_neg]
      have hp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) hp]
      linarith
    linarith
  have hh'0 : h' 0 = 0 := by simp [h']
  have hh0 : h 0 = 0 := by simp [h]
  suffices hnonneg : 0 ≤ h u by dsimp only [h] at hnonneg; linarith
  by_cases h0 : 0 ≤ u
  · have hmono : MonotoneOn h (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hh_deriv x).deriv]
      rw [interior_Icc] at hx
      have := hh'_mono (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (Set.mem_Iic.mpr (le_of_lt hx.2)) (le_of_lt hx.1)
      linarith
    rw [← hh0]
    exact hmono ⟨le_rfl, by norm_num⟩ ⟨h0, hu⟩ h0
  · push Not at h0
    have hanti : AntitoneOn h (Set.Iic (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic _)
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hh_deriv x).deriv]
      rw [interior_Iic] at hx
      have hxlt : x < 0 := Set.mem_Iio.mp hx
      have := hh'_mono (Set.mem_Iic.mpr (by linarith : x ≤ 1 / 2))
        (Set.mem_Iic.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) (le_of_lt hxlt)
      linarith
    rw [← hh0]
    exact hanti (le_of_lt h0) le_rfl (le_of_lt h0)

private lemma t08_phi_upper_of_ge_neg_one {u : ℝ} (hu : -1 ≤ u) :
    u + Real.exp (-u) - 1 ≤ 2 * u ^ 2 := by
  let k : ℝ → ℝ := fun x => 2 * x ^ 2 - (x + Real.exp (-x) - 1)
  let k' : ℝ → ℝ := fun x => 4 * x - 1 + Real.exp (-x)
  have hk_deriv : ∀ x : ℝ, HasDerivAt k (k' x) x := fun x => by
    have h1 : HasDerivAt (fun s => 2 * s ^ 2) (4 * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul (2 : ℝ) using 1; ring
    have h2 := ((hasDerivAt_id' x).fun_add (hasDerivAt_id' x).fun_neg.exp).fun_sub
      (hasDerivAt_const x (1 : ℝ))
    convert h1.fun_sub h2 using 1
    dsimp only [k']; ring
  have hk'_deriv : ∀ x : ℝ, HasDerivAt k' (4 - Real.exp (-x)) x := fun x => by
    have h1 := ((hasDerivAt_id' x).const_mul (4 : ℝ)).fun_sub (hasDerivAt_const x (1 : ℝ))
    have h2 := (hasDerivAt_id' x).fun_neg.exp
    convert h1.fun_add h2 using 1; ring
  have hk'_mono : MonotoneOn k' (Set.Ici (-1 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hk'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hk'_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hk'_deriv x).deriv]
    rw [interior_Ici] at hx
    have hle : Real.exp (-x) ≤ Real.exp (1 : ℝ) := Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
    have h4 : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hk'0 : k' 0 = 0 := by simp [k']
  have hk0 : k 0 = 0 := by simp [k]
  suffices hnonneg : 0 ≤ k u by dsimp only [k] at hnonneg; linarith
  by_cases h0 : 0 ≤ u
  · have hmono : MonotoneOn k (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hk_deriv x).deriv]
      rw [interior_Ici] at hx
      have hxgt : 0 < x := Set.mem_Ioi.mp hx
      have := hk'_mono (Set.mem_Ici.mpr (by norm_num : (-1 : ℝ) ≤ 0))
        (Set.mem_Ici.mpr (by linarith : (-1 : ℝ) ≤ x)) (le_of_lt hxgt)
      linarith
    rw [← hk0]
    exact hmono le_rfl h0 h0
  · push Not at h0
    have hanti : AntitoneOn k (Set.Icc (-1 : ℝ) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ => (hk_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hk_deriv x).differentiableAt.differentiableWithinAt) ?_
      intro x hx
      rw [(hk_deriv x).deriv]
      rw [interior_Icc] at hx
      have := hk'_mono (Set.mem_Ici.mpr (le_of_lt hx.1))
        (Set.mem_Ici.mpr (by norm_num : (-1 : ℝ) ≤ 0)) (le_of_lt hx.2)
      linarith
    rw [← hk0]
    exact hanti ⟨hu, le_of_lt h0⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt h0)

private lemma t08_exp_sub_lin_bound {u : ℝ} (hu : u ≤ 1) :
    |Real.exp u - 1 - u| ≤ 2 * u ^ 2 := by
  have hnn : 0 ≤ Real.exp u - 1 - u := by linarith [Real.add_one_le_exp u]
  rw [abs_of_nonneg hnn]
  have h := t08_phi_upper_of_ge_neg_one (u := -u) (by linarith)
  simp only [neg_neg, neg_sq] at h
  linarith

private lemma t08_phi_strict_mono_nonneg :
    StrictMonoOn (fun u : ℝ => u + Real.exp (-u) - 1) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun u : ℝ => u + Real.exp (-u) - 1) (1 - Real.exp (-x)) x := by
    have h1 := ((hasDerivAt_id' x).fun_add (hasDerivAt_id' x).fun_neg.exp).fun_sub
      (hasDerivAt_const x (1 : ℝ))
    convert h1 using 1; ring
  rw [hd.deriv]
  have : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith [Set.mem_Ioi.mp hx])
  rw [Real.exp_zero] at this
  linarith

private lemma t08_log_bounds {c : ℝ} (hc : |c - 1| ≤ 1 / 40) :
    |Real.log c| ≤ 2 * |c - 1| ∧ |Real.log c - (c - 1)| ≤ 2 * (c - 1) ^ 2 := by
  have hc_lo : 1 / 2 ≤ c := by linarith [(abs_le.mp hc).1]
  have hc_pos : 0 < c := by linarith
  have hup : Real.log c ≤ c - 1 := Real.log_le_sub_one_of_pos hc_pos
  have hlo : 1 - 1 / c ≤ Real.log c := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hc_pos)
    rw [Real.log_inv] at h
    rw [one_div]; linarith
  have hdiff_lo : -(2 * (c - 1) ^ 2) ≤ Real.log c - (c - 1) := by
    have h1 : 1 - 1 / c - (c - 1) = -((c - 1) ^ 2 / c) := by
      field_simp [ne_of_gt hc_pos]; ring
    have h2 : (c - 1) ^ 2 / c ≤ 2 * (c - 1) ^ 2 := by
      rw [div_le_iff₀ hc_pos]
      nlinarith [sq_nonneg (c - 1)]
    linarith
  have hdiff : |Real.log c - (c - 1)| ≤ 2 * (c - 1) ^ 2 := by
    rw [abs_le]; constructor <;> linarith
  have hlog : |Real.log c| ≤ 2 * |c - 1| := by
    have htri : |Real.log c| ≤ |Real.log c - (c - 1)| + |c - 1| := by
      have := abs_add_le (Real.log c - (c - 1)) (c - 1)
      simpa using this
    have hsq : 2 * (c - 1) ^ 2 ≤ |c - 1| := by
      rw [← sq_abs]
      have ha : |c - 1| ≤ 1 / 2 := by linarith
      nlinarith [abs_nonneg (c - 1)]
    linarith
  exact ⟨hlog, hdiff⟩

private lemma t08_int_exp_neg_two :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * t)) = 1 / 2 := by
  have hrew : (fun t : ℝ => Real.exp (-(2 * t))) = fun t : ℝ => Real.exp ((-2 : ℝ) * t) := by
    funext t; rw [neg_mul]
  rw [hrew, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0]
  norm_num

private lemma t08_int_t_exp_neg_two_integrable :
    MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-(2 * t))) (Set.Ioi (0 : ℝ)) := by
  have hdom0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp ((-1 : ℝ) * t)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have hcont : Continuous (fun t : ℝ => t * Real.exp (-(2 * t))) := by fun_prop
  refine hdom0.mono' (hcont.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, abs_of_pos (Real.exp_pos _)]
  have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hmul : t * Real.exp (-(2 * t)) ≤ Real.exp t * Real.exp (-(2 * t)) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  rw [← Real.exp_add] at hmul
  convert hmul using 2
  ring

private lemma t08_lv_linearization_bound {X v : ℝ → ℝ} {c : ℝ}
    (hc : |c - 1| ≤ 1 / 40) (hcne : c ≠ 1)
    (hLV : SatisfiesLVSystem X v) (hX0 : X 0 = c) (hv0 : v 0 = c)
    (hpos : ∀ t : ℝ, 0 < X t ∧ 0 < v t) :
    ∀ t : ℝ, 0 ≤ t →
      |Real.exp (3 * Real.log (v t) - Real.log (X t) - 2 * Real.log c) - 1 -
          (c - 1) * (4 * Real.sin t + 2 * (Real.cos t - 1))| ≤
        (2608 + 4000 * t) * (c - 1) ^ 2 := by
  let δX : ℝ → ℝ := fun t => Real.cos t - Real.sin t
  let δv : ℝ → ℝ := fun t => Real.cos t + Real.sin t
  set ε : ℝ := c - 1
  have hε_ne : ε ≠ 0 := sub_ne_zero.mpr hcne
  have hε_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε_ne
  have hc_pos : 0 < c := by linarith [(abs_le.mp hc).1]
  have hlog := t08_log_bounds hc
  let x : ℝ → ℝ := fun t => Real.log (X t)
  let y : ℝ → ℝ := fun t => Real.log (v t)
  have hx0 : x 0 = Real.log c := by simp [x, hX0]
  have hy0 : y 0 = Real.log c := by simp [y, hv0]
  have henergy : ∀ t : ℝ, smcLogEnergy (x t) (y t) = smcLogEnergy (Real.log c) (Real.log c) := by
    intro t
    have hcons := t07_smc_known_clock_uniqueness_and_conserved_orbit.2.2.2.1 X v hLV hpos t
    rw [hX0, hv0] at hcons
    have heq1 : smcLogEnergy (x t) (y t) = smcEnergy (X t) (v t) := by
      unfold smcLogEnergy smcEnergy
      dsimp only [x, y]
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (hpos t).1, Real.exp_log (hpos t).2,
        one_div, one_div]
    have heq2 : smcLogEnergy (Real.log c) (Real.log c) = smcEnergy c c := by
      unfold smcLogEnergy smcEnergy
      rw [Real.exp_neg, Real.exp_log hc_pos, one_div]
    linarith
  have hxy_bd : ∀ t : ℝ, |x t| ≤ 8 * |ε| ∧ |y t| ≤ 8 * |ε| := by
    intro t
    have hlog_ge : -1 ≤ Real.log c := by
      have : |Real.log c| ≤ 2 * (1 / 40 : ℝ) := le_trans hlog.1 (by linarith)
      linarith [(abs_le.mp this).1]
    have hphi_c : Real.log c + Real.exp (-Real.log c) - 1 ≤ 2 * (Real.log c) ^ 2 :=
      t08_phi_upper_of_ge_neg_one hlog_ge
    have hphi_sum : (x t + Real.exp (-x t) - 1) + (y t + Real.exp (-y t) - 1) ≤ 16 * ε ^ 2 := by
      have he := henergy t
      unfold smcLogEnergy at he
      have hsq : (Real.log c) ^ 2 ≤ 4 * ε ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hlog.1 2
        rw [sq_abs, mul_pow, sq_abs] at this
        linarith
      linarith
    have hlt_half : 16 * ε ^ 2 < 1 / 16 := by
      have : ε ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc 2
      linarith
    have hphi_half : (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) - 1 := by
      have := t08_phi_lower_of_le_half (u := 1 / 2) le_rfl
      linarith
    have hx_le : x t ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) - 1 < x t + Real.exp (-x t) - 1 :=
        t08_phi_strict_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) hgt
      linarith [t08_phi_nonneg (y t)]
    have hy_le : y t ≤ 1 / 2 := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 / 2 : ℝ) + Real.exp (-(1 / 2 : ℝ)) - 1 < y t + Real.exp (-y t) - 1 :=
        t08_phi_strict_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
          (Set.mem_Ici.mpr (by linarith)) hgt
      linarith [t08_phi_nonneg (x t)]
    have hx_sq : (x t) ^ 2 / 4 ≤ x t + Real.exp (-x t) - 1 := t08_phi_lower_of_le_half hx_le
    have hy_sq : (y t) ^ 2 / 4 ≤ y t + Real.exp (-y t) - 1 := t08_phi_lower_of_le_half hy_le
    have hx2 : (x t) ^ 2 ≤ (8 * |ε|) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (y t)]
    have hy2 : (y t) ^ 2 ≤ (8 * |ε|) ^ 2 := by
      rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (x t)]
    exact ⟨by nlinarith [sq_abs (x t), abs_nonneg (x t), abs_nonneg ε],
      by nlinarith [sq_abs (y t), abs_nonneg (y t), abs_nonneg ε]⟩
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (1 - Real.exp (y t)) t := fun t => by
    have hX := (hLV t).1
    have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
    have hd := hX.log hXne
    convert hd using 1
    dsimp only [y]
    rw [Real.exp_log (hpos t).2]
    field_simp [hXne]
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (Real.exp (y t) - Real.exp (y t - x t)) t := fun t => by
    have hv := (hLV t).2
    have hXne : X t ≠ 0 := ne_of_gt (hpos t).1
    have hvne : v t ≠ 0 := ne_of_gt (hpos t).2
    have hd := hv.log hvne
    convert hd using 1
    dsimp only [x, y]
    rw [Real.exp_sub, Real.exp_log (hpos t).1, Real.exp_log (hpos t).2]
    field_simp [hXne, hvne]
  let R₁ : ℝ → ℝ := fun t => x t - ε * δX t
  let R₂ : ℝ → ℝ := fun t => y t - ε * δv t
  let g₁ : ℝ → ℝ := fun t => 1 + y t - Real.exp (y t)
  let g₂ : ℝ → ℝ := fun t =>
    (Real.exp (y t) - 1 - y t) - (Real.exp (y t - x t) - 1 - (y t - x t))
  have hR₁_deriv : ∀ t : ℝ, HasDerivAt R₁ (-R₂ t + g₁ t) t := fun t => by
    have hδX : HasDerivAt δX (-δv t) t := by
      have h := (Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)
      convert h using 1; dsimp only [δv]; ring
    have hd := (hx_deriv t).fun_sub (hδX.const_mul ε)
    convert hd using 1
    dsimp only [R₂, g₁]; ring
  have hR₂_deriv : ∀ t : ℝ, HasDerivAt R₂ (R₁ t + g₂ t) t := fun t => by
    have hδv : HasDerivAt δv (δX t) t := by
      have h := (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)
      convert h using 1; dsimp only [δX]; ring
    have hd := (hy_deriv t).fun_sub (hδv.const_mul ε)
    convert hd using 1
    dsimp only [R₁, g₂]; ring
  have hg_bd : ∀ t : ℝ, |g₁ t| + |g₂ t| ≤ 1000 * ε ^ 2 := fun t => by
    have hxy := hxy_bd t
    have hy_le1 : y t ≤ 1 := by linarith [(abs_le.mp hxy.2).2]
    have hyx_le1 : y t - x t ≤ 1 := by linarith [(abs_le.mp hxy.1).1, (abs_le.mp hxy.2).2]
    have hg1 : |g₁ t| ≤ 2 * (y t) ^ 2 := by
      have h := t08_exp_sub_lin_bound hy_le1
      have heq : g₁ t = -(Real.exp (y t) - 1 - y t) := by dsimp only [g₁]; ring
      rw [heq, abs_neg]; exact h
    have hg2 : |g₂ t| ≤ 2 * (y t) ^ 2 + 2 * (y t - x t) ^ 2 := by
      have h1 := t08_exp_sub_lin_bound hy_le1
      have h2 := t08_exp_sub_lin_bound hyx_le1
      have htri := abs_sub (Real.exp (y t) - 1 - y t) (Real.exp (y t - x t) - 1 - (y t - x t))
      dsimp only [g₂]; linarith
    have hy2 : (y t) ^ 2 ≤ 64 * ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hxy.2 2
      rw [sq_abs, mul_pow, sq_abs] at this; linarith
    have hx2 : (x t) ^ 2 ≤ 64 * ε ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hxy.1 2
      rw [sq_abs, mul_pow, sq_abs] at this; linarith
    have hyx2 : (y t - x t) ^ 2 ≤ 256 * ε ^ 2 := by
      have htri : |y t - x t| ≤ 16 * |ε| := by
        have := abs_sub (y t) (x t); linarith
      have := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rw [sq_abs, mul_pow, sq_abs] at this; linarith
    linarith
  let S : ℝ → ℝ := fun t => Real.sqrt ((R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4)
  have hS_pos : ∀ t : ℝ, 0 < (R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4 := fun t => by
    have h4 : 0 < ε ^ 4 := by positivity
    nlinarith [sq_nonneg (R₁ t), sq_nonneg (R₂ t)]
  have hS_deriv : ∀ t : ℝ, HasDerivAt S ((R₁ t * g₁ t + R₂ t * g₂ t) / S t) t := fun t => by
    have hE : HasDerivAt (fun s => (R₁ s) ^ 2 + (R₂ s) ^ 2 + ε ^ 4)
        (2 * (R₁ t * g₁ t + R₂ t * g₂ t)) t := by
      have h1 := (hR₁_deriv t).pow 2
      have h2 := (hR₂_deriv t).pow 2
      have h3 := (h1.fun_add h2).fun_add (hasDerivAt_const t (ε ^ 4))
      convert h3 using 1; ring
    have hs := hE.sqrt (ne_of_gt (hS_pos t))
    convert hs using 1
    dsimp only [S]; ring
  have hS_bd : ∀ t : ℝ, 0 ≤ t → S t ≤ (3 + 1000 * t) * ε ^ 2 := by
    let ψ : ℝ → ℝ := fun t => S t - 1000 * ε ^ 2 * t
    have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ => ((hS_deriv t).fun_sub ((hasDerivAt_id' t).const_mul (1000 * ε ^ 2))).continuousAt.continuousWithinAt)
        (fun t _ => ((hS_deriv t).fun_sub ((hasDerivAt_id' t).const_mul (1000 * ε ^ 2))).differentiableAt.differentiableWithinAt) ?_
      intro t _
      have hd : HasDerivAt ψ ((R₁ t * g₁ t + R₂ t * g₂ t) / S t - 1000 * ε ^ 2) t := by
        have h := (hS_deriv t).fun_sub ((hasDerivAt_id' t).const_mul (1000 * ε ^ 2))
        convert h using 1; ring
      rw [hd.deriv]
      have hSp : 0 < S t := Real.sqrt_pos.mpr (hS_pos t)
      have hR1_le : |R₁ t| ≤ S t := by
        have hsq : (R₁ t) ^ 2 ≤ (R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4 := by
          nlinarith [sq_nonneg (R₂ t), sq_nonneg (ε ^ 2)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at this
      have hR2_le : |R₂ t| ≤ S t := by
        have hsq : (R₂ t) ^ 2 ≤ (R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4 := by
          nlinarith [sq_nonneg (R₁ t), sq_nonneg (ε ^ 2)]
        have := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq_eq_abs] at this
      have hnum : R₁ t * g₁ t + R₂ t * g₂ t ≤ S t * (|g₁ t| + |g₂ t|) := by
        have h1 : R₁ t * g₁ t ≤ |R₁ t| * |g₁ t| := by
          rw [← abs_mul]; exact le_abs_self _
        have h2 : R₂ t * g₂ t ≤ |R₂ t| * |g₂ t| := by
          rw [← abs_mul]; exact le_abs_self _
        have h3 : |R₁ t| * |g₁ t| ≤ S t * |g₁ t| := mul_le_mul_of_nonneg_right hR1_le (abs_nonneg _)
        have h4 : |R₂ t| * |g₂ t| ≤ S t * |g₂ t| := mul_le_mul_of_nonneg_right hR2_le (abs_nonneg _)
        linarith
      have hdiv : (R₁ t * g₁ t + R₂ t * g₂ t) / S t ≤ |g₁ t| + |g₂ t| := by
        rw [div_le_iff₀ hSp]; linarith
      linarith [hg_bd t]
    have hS0 : S 0 ≤ 3 * ε ^ 2 := by
      have hR10 : |R₁ 0| ≤ 2 * ε ^ 2 := by
        dsimp only [R₁, δX]; rw [hx0]; simp; exact hlog.2
      have hR20 : |R₂ 0| ≤ 2 * ε ^ 2 := by
        dsimp only [R₂, δv]; rw [hy0]; simp; exact hlog.2
      have h1 : (R₁ 0) ^ 2 ≤ 4 * ε ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hR10 2
        rw [sq_abs] at this; linarith
      have h2 : (R₂ 0) ^ 2 ≤ 4 * ε ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hR20 2
        rw [sq_abs] at this; linarith
      have hsum : (R₁ 0) ^ 2 + (R₂ 0) ^ 2 + ε ^ 4 ≤ (3 * ε ^ 2) ^ 2 := by linarith
      have := Real.sqrt_le_sqrt hsum
      rwa [Real.sqrt_sq (by positivity : 0 ≤ 3 * ε ^ 2)] at this
    intro t ht
    have hle := hψ_anti le_rfl ht ht
    dsimp only [ψ] at hle
    linarith
  intro t ht
  have hS := hS_bd t ht
  have hR1_le : |R₁ t| ≤ (3 + 1000 * t) * ε ^ 2 := by
    have hsq : (R₁ t) ^ 2 ≤ (R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4 := by
      nlinarith [sq_nonneg (R₂ t), sq_nonneg (ε ^ 2)]
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at this
    exact le_trans this hS
  have hR2_le : |R₂ t| ≤ (3 + 1000 * t) * ε ^ 2 := by
    have hsq : (R₂ t) ^ 2 ≤ (R₁ t) ^ 2 + (R₂ t) ^ 2 + ε ^ 4 := by
      nlinarith [sq_nonneg (R₁ t), sq_nonneg (ε ^ 2)]
    have := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at this
    exact le_trans this hS
  set u : ℝ := 3 * y t - x t - 2 * Real.log c
  set L : ℝ := 4 * Real.sin t + 2 * (Real.cos t - 1)
  have hu_sub : u - ε * L = 3 * R₂ t - R₁ t - 2 * (Real.log c - ε) := by
    dsimp only [u, L, R₁, R₂, δX, δv]; ring
  have hu_lin_bd : |u - ε * L| ≤ (16 + 4000 * t) * ε ^ 2 := by
    rw [hu_sub]
    have h1 := abs_sub (3 * R₂ t - R₁ t) (2 * (Real.log c - ε))
    have h2 := abs_sub (3 * R₂ t) (R₁ t)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [hlog.2]
  have hu_bd : |u| ≤ 36 * |ε| := by
    have hxy := hxy_bd t
    have h1 := abs_sub (3 * y t - x t) (2 * Real.log c)
    have h2 := abs_sub (3 * y t) (x t)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    linarith [hlog.1]
  have hu_le1 : u ≤ 1 := by linarith [(abs_le.mp hu_bd).2]
  have hexp_bd : |Real.exp u - 1 - u| ≤ 2592 * ε ^ 2 := by
    have h1 := t08_exp_sub_lin_bound hu_le1
    have h2 : u ^ 2 ≤ (36 * |ε|) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hu_bd 2
      rwa [sq_abs] at this
    rw [mul_pow, sq_abs] at h2
    linarith
  have htri : |Real.exp u - 1 - ε * L| ≤ |Real.exp u - 1 - u| + |u - ε * L| := by
    have h := abs_add_le (Real.exp u - 1 - u) (u - ε * L)
    convert h using 2; ring
  dsimp only [u, L, x, y, ε] at htri hexp_bd hu_lin_bd ⊢
  linarith

/-- Target 08 (§5.2 part 2, Theorem 1.4 part 3): Exact `6/5` first-variation slope
`∂_c H_c'(0⁺)|_{c=1} = 6/5` of the exact Kingman ARG single-diploid delay density along
the conserved-orbit SMC ambiguity family, separating every `c ≠ 1` sufficiently close to `1`
on the identical single-pair observable `(m(0), V₂(r))`. -/
theorem t08_exact_arg_six_fifths_separation :
    (2 * ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1)) = 6 / 5) ∧
    (let δX : ℝ → ℝ := fun t => Real.cos t - Real.sin t
     let δv : ℝ → ℝ := fun t => Real.cos t + Real.sin t
     δX 0 = 1 ∧ δv 0 = 1 ∧
     (∀ t : ℝ, HasDerivAt δX (-(δv t)) t ∧ HasDerivAt δv (δX t) t ∧
       δv t - δX t = 2 * Real.sin t ∧ δX t + δv t - 2 = 2 * (Real.cos t - 1))) ∧
    (∃ X v : ℝ → ℝ → ℝ,
      (∀ c : ℝ, 0 < c →
        SatisfiesLVSystem (X c) (v c) ∧ X c 0 = c ∧ v c 0 = c ∧
        ∀ t : ℝ, 0 < X c t ∧ 0 < v c t) ∧
      let argHPrime : ℝ → ℝ := fun c =>
        1 / 4 + 2 * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * ((X c t * v c t * Real.exp (-t) / c ^ 2) * (v c t / X c t) ^ 2)
      argHPrime 1 = 5 / 4 ∧
      HasDerivAt argHPrime (6 / 5) 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < |c - 1| → |c - 1| < δ → argHPrime c ≠ argHPrime 1) := by
  refine ⟨t08_exact_integral, ?_, ?_⟩
  · dsimp only
    refine ⟨by simp, by simp, fun t => ?_⟩
    refine ⟨?_, ?_, by ring, by ring⟩
    · convert (Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t) using 1; ring
    · convert (Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t) using 1; ring
  · have h_orb : ∀ c : ℝ, 0 < c → ∃ X v : ℝ → ℝ,
        SatisfiesLVSystem X v ∧ X 0 = c ∧ v 0 = c ∧
        (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, lo ≤ X t ∧ X t ≤ hi ∧ lo ≤ v t ∧ v t ≤ hi) := by
      intro c hc
      obtain ⟨X, v, hLV, hX0, hv0, hbd, _⟩ :=
        t07_smc_known_clock_uniqueness_and_conserved_orbit.2.2.2.2.2 c hc
      exact ⟨X, v, hLV, hX0, hv0, hbd⟩
    let X : ℝ → ℝ → ℝ := fun c =>
      if h1 : c = 1 then (fun _ => 1)
      else if hc : 0 < c then Classical.choose (h_orb c hc)
      else (fun _ => 1)
    let v : ℝ → ℝ → ℝ := fun c =>
      if h1 : c = 1 then (fun _ => 1)
      else if hc : 0 < c then Classical.choose (Classical.choose_spec (h_orb c hc))
      else (fun _ => 1)
    have hXv_prop : ∀ c : ℝ, 0 < c →
        SatisfiesLVSystem (X c) (v c) ∧ X c 0 = c ∧ v c 0 = c ∧
        (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, lo ≤ X c t ∧ X c t ≤ hi ∧ lo ≤ v c t ∧ v c t ≤ hi) := by
      intro c hc
      by_cases h1 : c = 1
      · subst h1
        have hX1 : X 1 = fun _ => 1 := by simp [X]
        have hv1 : v 1 = fun _ => 1 := by simp [v]
        rw [hX1, hv1]
        refine ⟨fun t => ⟨?_, ?_⟩, rfl, rfl, 1, 1, zero_lt_one, fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩⟩
        · simpa using hasDerivAt_const t (1 : ℝ)
        · simpa using hasDerivAt_const t (1 : ℝ)
      · have hX_eq : X c = Classical.choose (h_orb c hc) := by simp [X, h1, hc]
        have hv_eq : v c = Classical.choose (Classical.choose_spec (h_orb c hc)) := by simp [v, h1, hc]
        rw [hX_eq, hv_eq]
        exact Classical.choose_spec (Classical.choose_spec (h_orb c hc))
    have hXv_pos : ∀ c : ℝ, 0 < c → ∀ t : ℝ, 0 < X c t ∧ 0 < v c t := by
      intro c hc t
      obtain ⟨_, _, _, lo, hi, hlo, hbd⟩ := hXv_prop c hc
      exact ⟨lt_of_lt_of_le hlo (hbd t).1, lt_of_lt_of_le hlo (hbd t).2.2.1⟩
    refine ⟨X, v, fun c hc => ?_, ?_⟩
    · obtain ⟨hLV, hX0, hv0, _⟩ := hXv_prop c hc
      exact ⟨hLV, hX0, hv0, hXv_pos c hc⟩
    · dsimp only
      let argHPrime : ℝ → ℝ := fun c =>
        1 / 4 + 2 * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t) * ((X c t * v c t * Real.exp (-t) / c ^ 2) * (v c t / X c t) ^ 2)
      have harg1 : argHPrime 1 = 5 / 4 := by
        have hX1 : X 1 = fun _ => 1 := by simp [X]
        have hv1 : v 1 = fun _ => 1 := by simp [v]
        dsimp only [argHPrime]
        rw [hX1, hv1]
        have hrew : (fun t : ℝ => Real.exp (-t) * ((1 * 1 * Real.exp (-t) / (1 : ℝ) ^ 2) * (1 / 1) ^ 2)) =
            fun t : ℝ => Real.exp (-(2 * t)) := by
          funext t
          simp only [one_mul, one_pow, div_one, mul_one]
          rw [← Real.exp_add]; congr 1; ring
        rw [hrew, t08_int_exp_neg_two]
        norm_num
      have hderiv : HasDerivAt argHPrime (6 / 5) 1 := by
        let K_const : ℝ :=
          2 * (2608 * (1 / 2) + 4000 * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(2 * t)))
        have hI1_int : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(2 * t))) (Set.Ioi (0 : ℝ)) := by
          have h0 := integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
          exact h0.congr_fun (fun t _ => by dsimp only; rw [neg_mul]) measurableSet_Ioi
        have hL_int : MeasureTheory.IntegrableOn
            (fun t : ℝ => Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1)))
            (Set.Ioi (0 : ℝ)) := by
          have hdom : MeasureTheory.IntegrableOn (fun t : ℝ => (8 : ℝ) * Real.exp (-(2 * t)))
              (Set.Ioi (0 : ℝ)) := hI1_int.const_mul 8
          refine hdom.mono' ((by fun_prop : Continuous _).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
          filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h1 := abs_le.mp (Real.abs_sin_le_one t)
          have h2 := abs_le.mp (Real.abs_cos_le_one t)
          have hbd : |4 * Real.sin t + 2 * (Real.cos t - 1)| ≤ 8 := by
            rw [abs_le]; constructor <;> linarith
          calc Real.exp (-(2 * t)) * |4 * Real.sin t + 2 * (Real.cos t - 1)|
              ≤ Real.exp (-(2 * t)) * 8 := mul_le_mul_of_nonneg_left hbd (Real.exp_nonneg _)
            _ = 8 * Real.exp (-(2 * t)) := mul_comm _ _
        have hbound_near : ∀ c : ℝ, |c - 1| ≤ 1 / 40 →
            |argHPrime c - argHPrime 1 - (6 / 5) * (c - 1)| ≤ K_const * (c - 1) ^ 2 := by
          intro c hc
          by_cases hc1 : c = 1
          · subst hc1
            simp only [sub_self, mul_zero, abs_zero, zero_pow (by norm_num : 2 ≠ 0), le_refl]
          · have hc_pos : 0 < c := by linarith [(abs_le.mp hc).1]
            obtain ⟨hLV, hX0, hv0, lo, hi, hlo, hbd⟩ := hXv_prop c hc_pos
            have hpos := hXv_pos c hc_pos
            have hlin := t08_lv_linearization_bound hc hc1 hLV hX0 hv0 hpos
            let fc : ℝ → ℝ := fun t =>
              Real.exp (-t) * ((X c t * v c t * Real.exp (-t) / c ^ 2) * (v c t / X c t) ^ 2)
            have hfc_eq : ∀ t : ℝ, fc t =
                Real.exp (-(2 * t)) *
                  Real.exp (3 * Real.log (v c t) - Real.log (X c t) - 2 * Real.log c) := by
              intro t
              dsimp only [fc]
              have hXne : X c t ≠ 0 := ne_of_gt (hpos t).1
              have hvne : v c t ≠ 0 := ne_of_gt (hpos t).2
              have hcne : c ≠ 0 := ne_of_gt hc_pos
              have hexp : Real.exp (3 * Real.log (v c t) - Real.log (X c t) - 2 * Real.log c) =
                  (v c t) ^ 3 / (X c t * c ^ 2) := by
                rw [Real.exp_sub, Real.exp_sub,
                  show (3 : ℝ) * Real.log (v c t) = ((3 : ℕ) : ℝ) * Real.log (v c t) by norm_num,
                  Real.exp_nat_mul, Real.exp_log (hpos t).2,
                  Real.exp_log (hpos t).1,
                  show (2 : ℝ) * Real.log c = ((2 : ℕ) : ℝ) * Real.log c by norm_num,
                  Real.exp_nat_mul, Real.exp_log hc_pos]
                field_simp [hXne, hcne]
              rw [hexp]
              have hexp2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-(2 * t)) := by
                rw [← Real.exp_add]; congr 1; ring
              calc Real.exp (-t) * ((X c t * v c t * Real.exp (-t) / c ^ 2) * (v c t / X c t) ^ 2)
                  = (Real.exp (-t) * Real.exp (-t)) * ((v c t) ^ 3 / (X c t * c ^ 2)) := by
                    field_simp [hXne, hcne]
                _ = Real.exp (-(2 * t)) * ((v c t) ^ 3 / (X c t * c ^ 2)) := by rw [hexp2]
            have hfc_int : MeasureTheory.IntegrableOn fc (Set.Ioi (0 : ℝ)) := by
              have hM_nn : 0 ≤ hi ^ 3 / (lo * c ^ 2) := by
                have hhi_pos : 0 < hi := lt_of_lt_of_le hlo (le_trans (hbd 0).1 (hbd 0).2.1)
                positivity
              have hdom := hI1_int.const_mul (hi ^ 3 / (lo * c ^ 2))
              have hcont_X : Continuous (X c) := continuous_iff_continuousAt.mpr fun t => (hLV t).1.continuousAt
              have hcont_v : Continuous (v c) := continuous_iff_continuousAt.mpr fun t => (hLV t).2.continuousAt
              have hcont_fc : Continuous fc := by
                refine Continuous.mul (by fun_prop) ?_
                refine Continuous.mul ?_ ?_
                · exact ((hcont_X.mul hcont_v).mul (by fun_prop)).div_const (c ^ 2)
                · exact (hcont_v.div hcont_X (fun t => ne_of_gt (hpos t).1)).pow 2
              refine hdom.mono' (hcont_fc.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
              filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t _
              rw [hfc_eq t, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_pos (Real.exp_pos _)]
              have hexp_eq : Real.exp (3 * Real.log (v c t) - Real.log (X c t) - 2 * Real.log c) =
                  (v c t) ^ 3 / (X c t * c ^ 2) := by
                rw [Real.exp_sub, Real.exp_sub,
                  show (3 : ℝ) * Real.log (v c t) = ((3 : ℕ) : ℝ) * Real.log (v c t) by norm_num,
                  Real.exp_nat_mul, Real.exp_log (hpos t).2,
                  Real.exp_log (hpos t).1,
                  show (2 : ℝ) * Real.log c = ((2 : ℕ) : ℝ) * Real.log c by norm_num,
                  Real.exp_nat_mul, Real.exp_log hc_pos]
                field_simp [ne_of_gt (hpos t).1, ne_of_gt hc_pos]
              rw [hexp_eq]
              have hnum : (v c t) ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ (le_of_lt (hpos t).2) (hbd t).2.2.2 3
              have hden : lo * c ^ 2 ≤ X c t * c ^ 2 :=
                mul_le_mul_of_nonneg_right (hbd t).1 (sq_nonneg c)
              have hfrac : (v c t) ^ 3 / (X c t * c ^ 2) ≤ hi ^ 3 / (lo * c ^ 2) :=
                div_le_div₀ (pow_nonneg (le_trans (le_of_lt hlo) (le_trans (hbd t).2.2.1 (hbd t).2.2.2)) 3)
                  hnum (by positivity) hden
              calc Real.exp (-(2 * t)) * ((v c t) ^ 3 / (X c t * c ^ 2))
                  ≤ Real.exp (-(2 * t)) * (hi ^ 3 / (lo * c ^ 2)) :=
                    mul_le_mul_of_nonneg_left hfrac (Real.exp_nonneg _)
                _ = hi ^ 3 / (lo * c ^ 2) * Real.exp (-(2 * t)) := mul_comm _ _
            let diff : ℝ → ℝ := fun t =>
              fc t - Real.exp (-(2 * t)) -
                (c - 1) * (Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1)))
            have hdiff_int : MeasureTheory.IntegrableOn diff (Set.Ioi (0 : ℝ)) :=
              (hfc_int.sub hI1_int).sub (hL_int.const_mul (c - 1))
            have hdiff_eq : argHPrime c - argHPrime 1 - (6 / 5) * (c - 1) =
                2 * ∫ t in Set.Ioi (0 : ℝ), diff t := by
              have h1 : argHPrime c - argHPrime 1 =
                  2 * (∫ t in Set.Ioi (0 : ℝ), fc t) - 2 * (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * t))) := by
                rw [harg1, t08_int_exp_neg_two]
                dsimp only [argHPrime, fc]; ring
              have h2 : (6 / 5) * (c - 1) =
                  2 * ((c - 1) * ∫ t in Set.Ioi (0 : ℝ),
                    Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1))) := by
                rw [← t08_exact_integral]; ring
              rw [h1, h2]
              have hint_sub : ∫ t in Set.Ioi (0 : ℝ), diff t =
                  (∫ t in Set.Ioi (0 : ℝ), fc t) - (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * t))) -
                    (c - 1) * ∫ t in Set.Ioi (0 : ℝ),
                      Real.exp (-(2 * t)) * (4 * Real.sin t + 2 * (Real.cos t - 1)) := by
                have hsub1 : MeasureTheory.IntegrableOn (fun t => fc t - Real.exp (-(2 * t))) (Set.Ioi (0 : ℝ)) :=
                  hfc_int.sub hI1_int
                dsimp only [diff]
                rw [MeasureTheory.integral_sub hsub1 (hL_int.const_mul (c - 1)),
                  MeasureTheory.integral_sub hfc_int hI1_int, MeasureTheory.integral_const_mul]
              rw [hint_sub]; ring
            rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            let g_maj : ℝ → ℝ := fun t =>
              (2608 * Real.exp (-(2 * t)) + 4000 * (t * Real.exp (-(2 * t)))) * (c - 1) ^ 2
            have hg_maj_int : MeasureTheory.IntegrableOn g_maj (Set.Ioi (0 : ℝ)) :=
              ((hI1_int.const_mul 2608).add (t08_int_t_exp_neg_two_integrable.const_mul 4000)).mul_const ((c - 1) ^ 2)
            have hnorm_le : |∫ t in Set.Ioi (0 : ℝ), diff t| ≤ ∫ t in Set.Ioi (0 : ℝ), g_maj t := by
              calc |∫ t in Set.Ioi (0 : ℝ), diff t|
                  = ‖∫ t in Set.Ioi (0 : ℝ), diff t‖ := (Real.norm_eq_abs _).symm
                _ ≤ ∫ t in Set.Ioi (0 : ℝ), ‖diff t‖ := MeasureTheory.norm_integral_le_integral_norm _
                _ ≤ ∫ t in Set.Ioi (0 : ℝ), g_maj t := by
                    refine MeasureTheory.setIntegral_mono_on hdiff_int.norm hg_maj_int measurableSet_Ioi ?_
                    intro t ht
                    have ht0 : 0 ≤ t := le_of_lt ht
                    rw [Real.norm_eq_abs]
                    have hfac : diff t = Real.exp (-(2 * t)) *
                        (Real.exp (3 * Real.log (v c t) - Real.log (X c t) - 2 * Real.log c) - 1 -
                          (c - 1) * (4 * Real.sin t + 2 * (Real.cos t - 1))) := by
                      dsimp only [diff]; rw [hfc_eq t]; ring
                    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
                    calc Real.exp (-(2 * t)) *
                          |Real.exp (3 * Real.log (v c t) - Real.log (X c t) - 2 * Real.log c) - 1 -
                            (c - 1) * (4 * Real.sin t + 2 * (Real.cos t - 1))|
                        ≤ Real.exp (-(2 * t)) * ((2608 + 4000 * t) * (c - 1) ^ 2) :=
                          mul_le_mul_of_nonneg_left (hlin t ht0) (Real.exp_nonneg _)
                      _ = g_maj t := by dsimp only [g_maj]; ring
            have hmaj_eq : ∫ t in Set.Ioi (0 : ℝ), g_maj t =
                (2608 * (1 / 2) + 4000 * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(2 * t))) * (c - 1) ^ 2 := by
              dsimp only [g_maj]
              rw [MeasureTheory.integral_mul_const,
                MeasureTheory.integral_add (hI1_int.const_mul 2608) (t08_int_t_exp_neg_two_integrable.const_mul 4000),
                MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, t08_int_exp_neg_two]
            rw [hmaj_eq] at hnorm_le
            dsimp only [K_const]
            linarith
        rw [hasDerivAt_iff_isLittleO_nhds_zero]
        rw [Asymptotics.isLittleO_iff]
        intro r hr
        have hK_nn : 0 ≤ K_const := by
          dsimp only [K_const]
          have hint_nn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(2 * t)) :=
            MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht =>
              mul_nonneg (le_of_lt ht) (Real.exp_nonneg _)
          linarith
        set δ : ℝ := min (1 / 40 : ℝ) (r / (K_const + 1))
        have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr (by linarith))
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with h hh
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
        have hc_le : |(1 + h) - 1| ≤ 1 / 40 := by
          simpa using le_trans (le_of_lt hh) (min_le_left _ _)
        have hbd := hbound_near (1 + h) hc_le
        simp only [add_sub_cancel_left] at hbd
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hmul : K_const * h ^ 2 ≤ r * |h| := by
          rw [← sq_abs]
          have h1 : |h| ≤ r / (K_const + 1) := le_trans (le_of_lt hh) (min_le_right _ _)
          have h2 : K_const * |h| ≤ r := by
            have h3 : (K_const + 1) * |h| ≤ r := (le_div_iff₀' (by linarith : 0 < K_const + 1)).mp h1
            nlinarith [abs_nonneg h]
          nlinarith [abs_nonneg h]
        have heq_sub : argHPrime (1 + h) - argHPrime 1 - h * (6 / 5) =
            argHPrime (1 + h) - argHPrime 1 - (6 / 5) * h := by ring
        rw [smul_eq_mul, heq_sub]
        exact le_trans hbd hmul
      refine ⟨harg1, hderiv, ?_⟩
      have htend := (hasDerivAt_iff_tendsto_slope.mp hderiv)
      have hmem : Set.Ioo ((6 / 5 : ℝ) - 1) ((6 / 5 : ℝ) + 1) ∈ nhds (6 / 5 : ℝ) :=
        Ioo_mem_nhds (by norm_num) (by norm_num)
      have hev := htend.eventually hmem
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      refine ⟨δ, hδ_pos, fun c hc_pos hc_lt => ?_⟩
      have hc_ne : c ≠ 1 := by
        intro heq; subst heq; simp at hc_pos
      have hslope := hδ (show dist c 1 < δ by rwa [Real.dist_eq]) hc_ne
      rw [slope_def_field] at hslope
      intro heq
      change argHPrime c = argHPrime 1 at heq
      rw [heq, sub_self, zero_div] at hslope
      linarith [hslope.1]

end TwoLocusContrasts
