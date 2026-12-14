-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TwoLocusContrasts.Core.Basic

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### Helper: Piecewise-Constant Integral and Constant-Coefficient Mean ODE -/

private lemma integral_eq_const_mul_sub_of_Ico {f : ℝ → ℝ} {c x y : ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Set.Ico x y, f t = c) :
    ∫ t in x..y, f t = c * (y - x) := by
  rw [intervalIntegral.integral_of_le hxy, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ t in Set.Ioo x y, f t = ∫ _ in Set.Ioo x y, c :=
    setIntegral_congr_fun measurableSet_Ioo (fun t ht => hf t ⟨le_of_lt ht.1, ht.2⟩)
  rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma expFactor_const_left {a : ℝ → ℝ} {aMinus b δ x y : ℝ}
    (_hx : 0 ≤ x) (hxy : x ≤ y) (ha : ∀ t ∈ Set.Ico x y, a t = aMinus) :
    expFactor a (fun _ => δ) b x (y - x) = Real.exp (-((b * aMinus + 2 * δ) * (y - x))) := by
  unfold expFactor
  have hadd : x + (y - x) = y := by ring
  rw [hadd]
  congr 2
  exact integral_eq_const_mul_sub_of_Ico hxy (fun t ht => by rw [ha t ht])

private lemma expFactor_split {a : ℝ → ℝ} {aMinus aPlus b δ x τ y : ℝ}
    (hxτ : x ≤ τ) (hτy : τ ≤ y)
    (haL : ∀ t ∈ Set.Ico x τ, a t = aMinus)
    (haR : ∀ t ∈ Set.Ico τ y, a t = aPlus) :
    expFactor a (fun _ => δ) b x (y - x) =
      Real.exp (-((b * aMinus + 2 * δ) * (τ - x) + (b * aPlus + 2 * δ) * (y - τ))) := by
  unfold expFactor
  have hadd : x + (y - x) = y := by ring
  rw [hadd]
  congr 2
  have hintL : IntervalIntegrable (fun v => b * a v + 2 * δ) volume x τ := by
    have hcongr : Set.EqOn (fun v => b * a v + 2 * δ) (fun _ => b * aMinus + 2 * δ) (Set.Ioo x τ) :=
      fun v hv => by dsimp only; rw [haL v ⟨le_of_lt hv.1, hv.2⟩]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hxτ]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun hcongr.symm measurableSet_Ioo
  have hintR : IntervalIntegrable (fun v => b * a v + 2 * δ) volume τ y := by
    have hcongr : Set.EqOn (fun v => b * a v + 2 * δ) (fun _ => b * aPlus + 2 * δ) (Set.Ioo τ y) :=
      fun v hv => by dsimp only; rw [haR v ⟨le_of_lt hv.1, hv.2⟩]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hτy]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun hcongr.symm measurableSet_Ioo
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR]
  rw [integral_eq_const_mul_sub_of_Ico hxτ (fun v hv => by rw [haL v hv]),
    integral_eq_const_mul_sub_of_Ico hτy (fun v hv => by rw [haR v hv])]

private lemma linear_ode_unique_on_Icc {m₁ m₂ : ℝ → ℝ} {c κ t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (hm₁_c : ContinuousOn m₁ (Set.Icc t₁ t₂)) (hm₂_c : ContinuousOn m₂ (Set.Icc t₁ t₂))
    (hm₁_d : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt m₁ (c * m₁ t - κ) t)
    (hm₂_d : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt m₂ (c * m₂ t - κ) t)
    (h0 : m₁ t₁ = m₂ t₁) :
    ∀ t ∈ Set.Icc t₁ t₂, m₁ t = m₂ t := by
  let g : ℝ → ℝ := fun t => Real.exp (-(c * t)) * (m₁ t - m₂ t)
  have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
    (Continuous.continuousOn (by fun_prop)).mul (hm₁_c.sub hm₂_c)
  have hg_deriv : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt g 0 t := by
    intro t ht
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(c * u))) (Real.exp (-(c * t)) * (-c)) t := by
      have hl : HasDerivAt (fun u : ℝ => -(c * u)) (-c) t := by
        have h : (fun u : ℝ => -(c * u)) = (fun u : ℝ => (-c) * u) := by ext u; ring
        rw [h]; simpa using (hasDerivAt_id t).const_mul (-c)
      exact hl.exp
    have hd := he.mul ((hm₁_d t ht).sub (hm₂_d t ht))
    convert hd using 1
    simp only [Pi.sub_apply]
    ring
  have hg_mono : MonotoneOn g (Set.Icc t₁ t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hg_cont
      (fun u hu => by rw [interior_Icc] at hu; exact (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(hg_deriv u hu).deriv])
  have hg_anti : AntitoneOn g (Set.Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hg_cont
      (fun u hu => by rw [interior_Icc] at hu; exact (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [interior_Icc] at hu; rw [(hg_deriv u hu).deriv])
  have hg_const : ∀ t ∈ Set.Icc t₁ t₂, g t = g t₁ := fun t ht =>
    le_antisymm (hg_anti (Set.left_mem_Icc.mpr hle) ht ht.1)
      (hg_mono (Set.left_mem_Icc.mpr hle) ht ht.1)
  intro t ht
  have hgt := hg_const t ht
  have hg1 : g t₁ = 0 := by simp [g, h0]
  rw [hg1] at hgt
  have hsub : m₁ t - m₂ t = 0 := (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)
  linarith

/-! ### Part 1: Speed-2 Jump Amplitude `[F]_{2τ}` -/

private lemma speed2_jump (a m : ℝ → ℝ) (aMinus aPlus τ τ₂ δ : ℝ)
    (_haM : 0 < aMinus) (_haP : 0 < aPlus) (hτ : 0 < τ) (hτ₂ : τ < τ₂) (_hδ : 0 ≤ δ) (_hmτ : 0 < m τ)
    (haL : ∀ t ∈ Set.Ico 0 τ, a t = aMinus)
    (haR : ∀ t ∈ Set.Ico τ τ₂, a t = aPlus)
    (hm_cont : ContinuousAt m τ) :
    let A : ℝ → ℝ := fun t => a t * (m t) ^ 2 / 2
    let F : ℝ → ℝ := fun x => expFactor a (fun _ => δ) 3 0 (x / 2) * A (x / 2)
    Filter.Tendsto (fun h => F (2 * τ + h) - F (2 * τ - h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * ((m τ) ^ 2 / 2) * (aPlus - aMinus))) := by
  intro A F
  let fR : ℝ → ℝ := fun h =>
    Real.exp (-((3 * aMinus + 2 * δ) * τ + (3 * aPlus + 2 * δ) * (h / 2))) *
      (aPlus * (m (τ + h / 2)) ^ 2 / 2)
  let fL : ℝ → ℝ := fun h =>
    Real.exp (-((3 * aMinus + 2 * δ) * (τ - h / 2))) *
      (aMinus * (m (τ - h / 2)) ^ 2 / 2)
  have hev : (fun h => F (2 * τ + h) - F (2 * τ - h)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun h => fR h - fL h) := by
    have hmem : Set.Ioo (0 : ℝ) (min (2 * τ) (2 * (τ₂ - τ))) ∈ nhdsWithin 0 (Set.Ioi 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio (min (2 * τ) (2 * (τ₂ - τ))), isOpen_Iio,
        lt_min (by linarith) (by linarith), fun h hh => ⟨hh.2, hh.1⟩⟩
    filter_upwards [hmem] with h hh
    have hh_pos : 0 < h := hh.1
    have hh_1 : h < 2 * τ := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hh_2 : h < 2 * (τ₂ - τ) := lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hargR : (2 * τ + h) / 2 = τ + h / 2 := by ring
    have hargL : (2 * τ - h) / 2 = τ - h / 2 := by ring
    have hFR : F (2 * τ + h) = fR h := by
      dsimp [F, A, fR]
      rw [hargR]
      have ha_r : a (τ + h / 2) = aPlus := haR (τ + h / 2) ⟨by linarith, by linarith⟩
      have hexp_r : expFactor a (fun _ => δ) 3 0 (τ + h / 2) =
          Real.exp (-((3 * aMinus + 2 * δ) * τ + (3 * aPlus + 2 * δ) * (h / 2))) := by
        have hsp := expFactor_split (a := a) (aMinus := aMinus) (aPlus := aPlus) (b := 3) (δ := δ)
          (x := 0) (τ := τ) (y := τ + h / 2) (le_of_lt hτ) (by linarith) haL
          (fun t ht => haR t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩)
        simpa [sub_zero, add_sub_cancel_left] using hsp
      rw [ha_r, hexp_r]
    have hFL : F (2 * τ - h) = fL h := by
      dsimp [F, A, fL]
      rw [hargL]
      have ha_l : a (τ - h / 2) = aMinus := haL (τ - h / 2) ⟨by linarith, by linarith⟩
      have hexp_l : expFactor a (fun _ => δ) 3 0 (τ - h / 2) =
          Real.exp (-((3 * aMinus + 2 * δ) * (τ - h / 2))) := by
        have hsp := expFactor_const_left (a := a) (aMinus := aMinus) (b := 3) (δ := δ)
          (x := 0) (y := τ - h / 2) le_rfl (by linarith)
          (fun t ht => haL t ⟨ht.1, lt_trans ht.2 (by linarith)⟩)
        simpa [sub_zero] using hsp
      rw [ha_l, hexp_l]
    rw [hFR, hFL]
  have htend_R : Tendsto fR (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (aPlus * (m τ) ^ 2 / 2))) := by
    have hmR : Tendsto (fun h : ℝ => m (τ + h / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (m τ)) := by
      refine hm_cont.tendsto.comp ?_
      have hlin : Tendsto (fun h : ℝ => τ + h / 2) (nhds 0) (nhds (τ + 0 / 2)) :=
        (continuous_const.add (continuous_id.div_const 2)).continuousAt.tendsto
      simpa using hlin.mono_left nhdsWithin_le_nhds
    have hexpR : Tendsto (fun h : ℝ => Real.exp (-((3 * aMinus + 2 * δ) * τ + (3 * aPlus + 2 * δ) * (h / 2))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)))) := by
      have hc : Continuous (fun h : ℝ => Real.exp (-((3 * aMinus + 2 * δ) * τ + (3 * aPlus + 2 * δ) * (h / 2)))) := by
        fun_prop
      have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    exact hexpR.mul (((hmR.pow 2).const_mul aPlus).div_const 2)
  have htend_L : Tendsto fL (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (aMinus * (m τ) ^ 2 / 2))) := by
    have hmL : Tendsto (fun h : ℝ => m (τ - h / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (m τ)) := by
      refine hm_cont.tendsto.comp ?_
      have hlin : Tendsto (fun h : ℝ => τ - h / 2) (nhds 0) (nhds (τ - 0 / 2)) :=
        (continuous_const.sub (continuous_id.div_const 2)).continuousAt.tendsto
      simpa using hlin.mono_left nhdsWithin_le_nhds
    have hexpL : Tendsto (fun h : ℝ => Real.exp (-((3 * aMinus + 2 * δ) * (τ - h / 2))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)))) := by
      have hc : Continuous (fun h : ℝ => Real.exp (-((3 * aMinus + 2 * δ) * (τ - h / 2)))) := by
        fun_prop
      have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    exact hexpL.mul (((hmL.pow 2).const_mul aMinus).div_const 2)
  have hsub := htend_R.sub htend_L
  have hlim : Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (aPlus * (m τ) ^ 2 / 2) -
      Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (aMinus * (m τ) ^ 2 / 2) =
      Real.exp (-((3 * aMinus + 2 * δ) * τ)) * ((m τ) ^ 2 / 2) * (aPlus - aMinus) := by ring
  rw [hlim] at hsub
  exact hsub.congr' hev.symm

/-! ### Part 2: Speed-1 First-Iterate Derivative Kink `[G']_τ` -/

private lemma hasDerivAt_sep_int (α β : ℝ) (τ : ℝ) :
    ∃ L : ℝ, HasDerivAt (fun x => Real.exp (α * x) * ∫ u in (0 : ℝ)..x, Real.exp (β * u)) L τ := by
  have hint : ∀ x : ℝ, IntervalIntegrable (fun u => Real.exp (β * u)) volume 0 x :=
    fun x => (Continuous.intervalIntegrable (by fun_prop) 0 x)
  have hI : HasDerivAt (fun x => ∫ u in (0 : ℝ)..x, Real.exp (β * u)) (Real.exp (β * τ)) τ :=
    intervalIntegral.integral_hasDerivAt_right (hint τ)
      (Continuous.stronglyMeasurableAtFilter (by fun_prop) volume (nhds τ))
      (Continuous.continuousAt (by fun_prop))
  have hE : HasDerivAt (fun x => Real.exp (α * x)) (Real.exp (α * τ) * α) τ := by
    have hl : HasDerivAt (fun x => α * x) α τ := by simpa using (hasDerivAt_id τ).const_mul α
    exact hl.exp
  exact ⟨_, hE.mul hI⟩

private lemma speed1_kink (a m : ℝ → ℝ) (aMinus aPlus τ τ₂ κ δ : ℝ)
    (haM : 0 < aMinus) (_haP : 0 < aPlus) (hτ : 0 < τ) (hτ₂ : τ < τ₂) (_hκ : 0 < κ) (hδ : 0 ≤ δ)
    (_hmτ : 0 < m τ)
    (haL : ∀ t ∈ Set.Ico 0 τ, a t = aMinus)
    (haR : ∀ t ∈ Set.Ico τ τ₂, a t = aPlus)
    (hm_cont : ContinuousOn m (Set.Ico 0 τ₂))
    (hm_ode : ∀ t ∈ Set.Ioo 0 τ, HasDerivAt m ((aMinus + δ) * m t - κ) t) :
    let A : ℝ → ℝ := fun t => a t * (m t) ^ 2 / 2
    let G : ℝ → ℝ := fun x =>
      ∫ u in (0 : ℝ)..x,
        expFactor a (fun _ => δ) 5 0 u * a u *
          expFactor a (fun _ => δ) 3 u ((x - u) / 2) * A ((x + u) / 2)
    Filter.Tendsto
      (fun h => (G (τ + h) - G τ) / h - (G τ - G (τ - h)) / h)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
        ((aPlus - aMinus) * (m τ) ^ 2 / 2))) := by
  intro A G
  -- Smooth left-regime extension m_L matching m identically on [0, τ]
  set lam : ℝ := aMinus + δ
  have hlam_pos : 0 < lam := by linarith
  set c₁ : ℝ := m 0 - κ / lam
  set c₀ : ℝ := κ / lam
  let mL : ℝ → ℝ := fun t => c₁ * Real.exp (lam * t) + c₀
  have hmL_ode : ∀ t : ℝ, HasDerivAt mL (lam * mL t - κ) t := by
    intro t
    have h1 : HasDerivAt (fun u => lam * u) lam t := by simpa using (hasDerivAt_id t).const_mul lam
    have h2 : HasDerivAt mL (c₁ * (Real.exp (lam * t) * lam)) t :=
      (h1.exp.const_mul c₁).add_const c₀
    convert h2 using 1
    dsimp [mL, c₀]; field_simp [ne_of_gt hlam_pos]; ring
  have hm_eq_mL : ∀ t ∈ Set.Icc 0 τ, m t = mL t := by
    refine linear_ode_unique_on_Icc (le_of_lt hτ)
      (hm_cont.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hτ₂⟩))
      (Continuous.continuousOn (by fun_prop))
      hm_ode (fun t _ => hmL_ode t) ?_
    simp [mL, c₁, c₀]
  have hmL_τ : mL τ = m τ := (hm_eq_mL τ ⟨le_of_lt hτ, le_rfl⟩).symm
  -- Smooth left-regime integrand φL(x, u) and integral GLeft(x)
  let φL : ℝ → ℝ → ℝ := fun x u =>
    Real.exp (-((5 * aMinus + 2 * δ) * u)) * aMinus *
      Real.exp (-((3 * aMinus + 2 * δ) * ((x - u) / 2))) *
      (aMinus * (mL ((x + u) / 2)) ^ 2 / 2)
  let GLeft : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, φL x u
  -- GLeft is differentiable at τ (sum of 3 separable exponential integrals!)
  have hGLeft_deriv : ∃ L : ℝ, HasDerivAt GLeft L τ := by
    set μ : ℝ := (3 * aMinus + 2 * δ) / 2
    set ν : ℝ := (5 * aMinus + 2 * δ)
    obtain ⟨L1, hL1⟩ := hasDerivAt_sep_int (lam - μ) (lam + μ - ν) τ
    obtain ⟨L2, hL2⟩ := hasDerivAt_sep_int (lam / 2 - μ) (lam / 2 + μ - ν) τ
    obtain ⟨L3, hL3⟩ := hasDerivAt_sep_int (-μ) (μ - ν) τ
    let k1 : ℝ := aMinus ^ 2 / 2 * c₁ ^ 2
    let k2 : ℝ := aMinus ^ 2 / 2 * (2 * c₁ * c₀)
    let k3 : ℝ := aMinus ^ 2 / 2 * c₀ ^ 2
    have hGLeft_eq : GLeft = fun x =>
        k1 * (Real.exp ((lam - μ) * x) * ∫ u in (0 : ℝ)..x, Real.exp ((lam + μ - ν) * u)) +
        k2 * (Real.exp ((lam / 2 - μ) * x) * ∫ u in (0 : ℝ)..x, Real.exp ((lam / 2 + μ - ν) * u)) +
        k3 * (Real.exp ((-μ) * x) * ∫ u in (0 : ℝ)..x, Real.exp ((μ - ν) * u)) := by
      ext x
      have hi1 : IntervalIntegrable (fun u => k1 * Real.exp ((lam - μ) * x) * Real.exp ((lam + μ - ν) * u))
          volume 0 x := Continuous.intervalIntegrable (by fun_prop) 0 x
      have hi2 : IntervalIntegrable (fun u => k2 * Real.exp ((lam / 2 - μ) * x) * Real.exp ((lam / 2 + μ - ν) * u))
          volume 0 x := Continuous.intervalIntegrable (by fun_prop) 0 x
      have hi3 : IntervalIntegrable (fun u => k3 * Real.exp ((-μ) * x) * Real.exp ((μ - ν) * u))
          volume 0 x := Continuous.intervalIntegrable (by fun_prop) 0 x
      dsimp [GLeft]
      have hpt : ∀ u : ℝ, φL x u =
          k1 * Real.exp ((lam - μ) * x) * Real.exp ((lam + μ - ν) * u) +
          k2 * Real.exp ((lam / 2 - μ) * x) * Real.exp ((lam / 2 + μ - ν) * u) +
          k3 * Real.exp ((-μ) * x) * Real.exp ((μ - ν) * u) := by
        intro u
        dsimp [φL, mL, k1, k2, k3, μ, ν]
        have hsq : (c₁ * Real.exp (lam * ((x + u) / 2)) + c₀) ^ 2 =
            c₁ ^ 2 * Real.exp (lam * x + lam * u) +
            2 * c₁ * c₀ * Real.exp (lam / 2 * x + lam / 2 * u) + c₀ ^ 2 := by
          have he1 : (Real.exp (lam * ((x + u) / 2))) ^ 2 = Real.exp (lam * x + lam * u) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          have he2 : Real.exp (lam * ((x + u) / 2)) = Real.exp (lam / 2 * x + lam / 2 * u) := by
            congr 1; ring
          calc (c₁ * Real.exp (lam * ((x + u) / 2)) + c₀) ^ 2
              = c₁ ^ 2 * (Real.exp (lam * ((x + u) / 2))) ^ 2 +
                  2 * c₁ * c₀ * Real.exp (lam * ((x + u) / 2)) + c₀ ^ 2 := by ring
            _ = _ := by rw [he1, he2]
        rw [hsq]
        have hexp1 : Real.exp (-((5 * aMinus + 2 * δ) * u)) * Real.exp (-((3 * aMinus + 2 * δ) * ((x - u) / 2))) *
            Real.exp (lam * x + lam * u) =
            Real.exp ((lam - (3 * aMinus + 2 * δ) / 2) * x) *
            Real.exp ((lam + (3 * aMinus + 2 * δ) / 2 - (5 * aMinus + 2 * δ)) * u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hexp2 : Real.exp (-((5 * aMinus + 2 * δ) * u)) * Real.exp (-((3 * aMinus + 2 * δ) * ((x - u) / 2))) *
            Real.exp (lam / 2 * x + lam / 2 * u) =
            Real.exp ((lam / 2 - (3 * aMinus + 2 * δ) / 2) * x) *
            Real.exp ((lam / 2 + (3 * aMinus + 2 * δ) / 2 - (5 * aMinus + 2 * δ)) * u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hexp3 : Real.exp (-((5 * aMinus + 2 * δ) * u)) * Real.exp (-((3 * aMinus + 2 * δ) * ((x - u) / 2))) =
            Real.exp (-((3 * aMinus + 2 * δ) / 2) * x) *
            Real.exp (((3 * aMinus + 2 * δ) / 2 - (5 * aMinus + 2 * δ)) * u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        linear_combination
          (aMinus ^ 2 / 2 * c₁ ^ 2) * hexp1 +
          (aMinus ^ 2 / 2 * (2 * c₁ * c₀)) * hexp2 +
          (aMinus ^ 2 / 2 * c₀ ^ 2) * hexp3
      have heq_int : (∫ u in (0 : ℝ)..x, φL x u) =
          ∫ u in (0 : ℝ)..x,
            (k1 * Real.exp ((lam - μ) * x) * Real.exp ((lam + μ - ν) * u) +
             k2 * Real.exp ((lam / 2 - μ) * x) * Real.exp ((lam / 2 + μ - ν) * u) +
             k3 * Real.exp ((-μ) * x) * Real.exp ((μ - ν) * u)) :=
        intervalIntegral.integral_congr (fun u _ => hpt u)
      rw [heq_int, intervalIntegral.integral_add (hi1.add hi2) hi3,
        intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    rw [hGLeft_eq]
    exact ⟨_, ((hL1.const_mul k1).add (hL2.const_mul k2)).add (hL3.const_mul k3)⟩
  obtain ⟨L, hGLeft_d⟩ := hGLeft_deriv
  -- Difference of left and right difference quotients of GLeft tends to 0
  have hGLeft_zero : Tendsto (fun h => (GLeft (τ + h) - GLeft τ) / h - (GLeft τ - GLeft (τ - h)) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hR : Tendsto (fun h => (GLeft (τ + h) - GLeft τ) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hGLeft_d).mono_left
        (nhdsWithin_mono 0 (fun h hh => ne_of_gt hh))
      refine hs.congr (fun h => ?_)
      simp [smul_eq_mul, div_eq_inv_mul]
    have hL : Tendsto (fun h => (GLeft τ - GLeft (τ - h)) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      have hs := hasDerivAt_iff_tendsto_slope_zero.mp hGLeft_d
      have hneg : Tendsto (fun h : ℝ => -h) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by
          have ht := (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using ht, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with h hh
        exact neg_ne_zero.mpr (ne_of_gt hh)
      refine (hs.comp hneg).congr (fun h => ?_)
      dsimp
      rw [inv_neg, div_eq_inv_mul, ← sub_eq_add_neg]
      ring
    simpa using hR.sub hL
  -- Integrand of G
  let φ : ℝ → ℝ → ℝ := fun x u =>
    expFactor a (fun _ => δ) 5 0 u * a u *
      expFactor a (fun _ => δ) 3 u ((x - u) / 2) * A ((x + u) / 2)
  -- For x ∈ [0, τ], G x = GLeft x
  have hG_eq_GLeft : ∀ x ∈ Set.Icc 0 τ, G x = GLeft x := by
    intro x hx
    dsimp [G, GLeft]
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
    have hu_lt : u < τ := lt_of_lt_of_le hu.2 hx.2
    have hmid_lt : (x + u) / 2 < τ := by linarith [hx.2, hu.2]
    have hmid_nn : 0 ≤ (x + u) / 2 := by linarith [hx.1, hu.1]
    have ha_u : a u = aMinus := haL u ⟨le_of_lt hu.1, hu_lt⟩
    have ha_mid : a ((x + u) / 2) = aMinus := haL ((x + u) / 2) ⟨hmid_nn, hmid_lt⟩
    have hm_mid : m ((x + u) / 2) = mL ((x + u) / 2) := hm_eq_mL _ ⟨hmid_nn, le_of_lt hmid_lt⟩
    have hE1 : expFactor a (fun _ => δ) 5 0 u = Real.exp (-((5 * aMinus + 2 * δ) * u)) := by
      have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 5) (δ := δ)
        le_rfl (le_of_lt hu.1) (fun t ht => haL t ⟨ht.1, lt_trans ht.2 hu_lt⟩)
      simpa [sub_zero] using this
    have hE2 : expFactor a (fun _ => δ) 3 u ((x - u) / 2) =
        Real.exp (-((3 * aMinus + 2 * δ) * ((x - u) / 2))) := by
      have harg : (x + u) / 2 - u = (x - u) / 2 := by ring
      have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 3) (δ := δ)
        (le_of_lt hu.1) (by linarith [hu.2])
        (fun t ht => haL t ⟨le_trans (le_of_lt hu.1) ht.1, lt_trans ht.2 hmid_lt⟩)
      simpa [harg] using this
    dsimp [φL, A]
    rw [hE1, ha_u, hE2, ha_mid, hm_mid]
  -- Now prove (G (τ + h) - GLeft (τ + h)) / h → E₁(0, τ) * (aPlus + 2 * aMinus) * ((aPlus - aMinus) * m τ ^ 2 / 2)
  set target : ℝ := Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
    ((aPlus - aMinus) * (m τ) ^ 2 / 2)
  set lim1 : ℝ := Real.exp (-((5 * aMinus + 2 * δ) * τ)) * aMinus * ((aPlus - aMinus) * (m τ) ^ 2 / 2)
  set lim2 : ℝ := Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus ^ 2 - aMinus ^ 2) * ((m τ) ^ 2 / 2)
  have hlim_sum : lim1 + lim2 = target := by dsimp [lim1, lim2, target]; ring
  have hdiff_tend : Tendsto (fun h => (G (τ + h) - GLeft (τ + h)) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds target) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- For u ∈ (τ - h, τ), φ (τ+h) u - φL (τ+h) u → lim1; for u ∈ (τ, τ+h), → lim2
    -- Use continuity of m at τ and exp at 0
    have hm_at : ContinuousAt m τ := hm_cont.continuousAt (Ico_mem_nhds hτ hτ₂)
    have hcont_m_both : ∀ η > 0, ∃ δm > 0, ∀ t : ℝ, |t - τ| < δm →
        |m t - m τ| < η ∧ |mL t - m τ| < η := by
      intro η hη
      rw [Metric.continuousAt_iff] at hm_at
      obtain ⟨d1, hd1, h1⟩ := hm_at η hη
      have hmL_at : ContinuousAt mL τ := (Continuous.continuousAt (by fun_prop))
      rw [Metric.continuousAt_iff] at hmL_at
      obtain ⟨d2, hd2, h2⟩ := hmL_at η hη
      refine ⟨min d1 d2, lt_min hd1 hd2, fun t ht => ?_⟩
      refine ⟨?_, ?_⟩
      · have := h1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_left _ _))
        rwa [Real.dist_eq] at this
      · have := h2 (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
        rwa [Real.dist_eq, hmL_τ] at this
    -- Explicit closed-form continuous functions ψ₁(h, s) on [0, 1] for u = τ - h + h * s
    -- and ψ₂(h, s) on [0, 1] for u = τ + h * s
    let ψ₁ : ℝ × ℝ → ℝ := fun p =>
      let h := p.1; let s := p.2; let u := τ - h + h * s
      Real.exp (-((5 * aMinus + 2 * δ) * u)) * aMinus *
        (Real.exp (-((3 * aMinus + 2 * δ) * (τ - u) + (3 * aPlus + 2 * δ) * ((τ + h + u) / 2 - τ))) *
          (aPlus * (m ((τ + h + u) / 2)) ^ 2 / 2) -
         Real.exp (-((3 * aMinus + 2 * δ) * ((τ + h - u) / 2))) *
          (aMinus * (mL ((τ + h + u) / 2)) ^ 2 / 2))
    let ψ₂ : ℝ × ℝ → ℝ := fun p =>
      let h := p.1; let s := p.2; let u := τ + h * s
      Real.exp (-((5 * aMinus + 2 * δ) * τ + (5 * aPlus + 2 * δ) * (u - τ))) * aPlus *
        Real.exp (-((3 * aPlus + 2 * δ) * ((τ + h - u) / 2))) *
        (aPlus * (m ((τ + h + u) / 2)) ^ 2 / 2) -
      Real.exp (-((5 * aMinus + 2 * δ) * u)) * aMinus *
        Real.exp (-((3 * aMinus + 2 * δ) * ((τ + h - u) / 2))) *
        (aMinus * (mL ((τ + h + u) / 2)) ^ 2 / 2)
    have hψ₁_val0 : ∀ s : ℝ, ψ₁ (0, s) = lim1 := by
      intro s
      have hmid : (τ + 0 + (τ - 0 + 0 * s)) / 2 = τ := by ring
      have hdiff0 : (τ + 0 - (τ - 0 + 0 * s)) / 2 = 0 := by ring
      have hu0 : τ - 0 + 0 * s = τ := by ring
      dsimp [ψ₁, lim1]
      rw [hmid, hdiff0, hu0, hmL_τ]
      simp only [sub_self, mul_zero, add_zero, neg_zero, Real.exp_zero]
      ring
    have hψ₂_val0 : ∀ s : ℝ, ψ₂ (0, s) = lim2 := by
      intro s
      have hmid : (τ + 0 + (τ + 0 * s)) / 2 = τ := by ring
      have hdiff0 : (τ + 0 - (τ + 0 * s)) / 2 = 0 := by ring
      have hu0 : τ + 0 * s = τ := by ring
      dsimp [ψ₂, lim2]
      rw [hmid, hdiff0, hu0, hmL_τ]
      simp only [sub_self, mul_zero, add_zero, neg_zero, Real.exp_zero]
      ring
    -- Joint continuity of ψ₁, ψ₂ on [0, r] × [0, 1] for r = min (τ / 2) ((τ₂ - τ) / 2)
    set r : ℝ := min (τ / 2) ((τ₂ - τ) / 2)
    have hr_pos : 0 < r := lt_min (by linarith) (by linarith)
    have hψ₁_cont : ContinuousOn ψ₁ (Set.Icc 0 r ×ˢ Set.Icc 0 1) := by
      have hm_comp : ContinuousOn (fun p : ℝ × ℝ => m ((τ + p.1 + (τ - p.1 + p.1 * p.2)) / 2))
          (Set.Icc 0 r ×ˢ Set.Icc 0 1) := by
        refine hm_cont.comp (Continuous.continuousOn (by fun_prop)) ?_
        rintro ⟨h, s⟩ ⟨hh, hs⟩
        have hr1 : h ≤ τ / 2 := le_trans hh.2 (min_le_left _ _)
        have hr2 : h ≤ (τ₂ - τ) / 2 := le_trans hh.2 (min_le_right _ _)
        exact ⟨by nlinarith [hh.1, hs.1], by nlinarith [hh.1, hs.2]⟩
      dsimp [ψ₁]
      refine ((Continuous.continuousOn (by fun_prop)).mul ?_)
      refine ((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_const.mul (hm_comp.pow 2)).div_const 2)).sub
        (Continuous.continuousOn (by fun_prop))
    have hψ₂_cont : ContinuousOn ψ₂ (Set.Icc 0 r ×ˢ Set.Icc 0 1) := by
      have hm_comp : ContinuousOn (fun p : ℝ × ℝ => m ((τ + p.1 + (τ + p.1 * p.2)) / 2))
          (Set.Icc 0 r ×ˢ Set.Icc 0 1) := by
        refine hm_cont.comp (Continuous.continuousOn (by fun_prop)) ?_
        rintro ⟨h, s⟩ ⟨hh, hs⟩
        have hr2 : h ≤ (τ₂ - τ) / 2 := le_trans hh.2 (min_le_right _ _)
        exact ⟨by nlinarith [hh.1, hs.1], by nlinarith [hh.1, hs.2]⟩
      dsimp [ψ₂]
      refine ((Continuous.continuousOn (by fun_prop)).mul
        ((continuousOn_const.mul (hm_comp.pow 2)).div_const 2)).sub
        (Continuous.continuousOn (by fun_prop))
    have hcomp : IsCompact (Set.Icc (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    have huc1 := hcomp.uniformContinuousOn_of_continuous hψ₁_cont
    have huc2 := hcomp.uniformContinuousOn_of_continuous hψ₂_cont
    rw [Metric.uniformContinuousOn_iff] at huc1 huc2
    obtain ⟨d1, hd1_pos, hd1⟩ := huc1 (ε / 3) (by linarith)
    obtain ⟨d2, hd2_pos, hd2⟩ := huc2 (ε / 3) (by linarith)
    refine ⟨min r (min d1 d2), lt_min hr_pos (lt_min hd1_pos hd2_pos), fun h hh hdist => ?_⟩
    have hh_pos : 0 < h := Set.mem_Ioi.mp hh
    have hh_lt : h < min r (min d1 d2) := by rwa [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hdist
    have hh_r : h ≤ r := le_of_lt (lt_of_lt_of_le hh_lt (min_le_left _ _))
    have hh_d1 : h < d1 := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hh_d2 : h < d2 := lt_of_lt_of_le hh_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have hh_τ : h < τ := lt_of_le_of_lt hh_r (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hh_τ₂ : τ + h < τ₂ := by
      have : h ≤ (τ₂ - τ) / 2 := le_trans hh_r (min_le_right _ _)
      linarith
    -- Show G (τ + h) - GLeft (τ + h) = h * ∫_0^1 ψ₁ (h, s) ds + h * ∫_0^1 ψ₂ (h, s) ds
    have hint_φ1 : IntervalIntegrable (φ (τ + h)) volume 0 (τ - h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      have hcongr : Set.EqOn (φ (τ + h)) (φL (τ + h)) (Set.Ioo 0 (τ - h)) := by
        intro u hu
        have hu_lt : u < τ := by linarith [hu.2]
        have hmid_lt : (τ + h + u) / 2 < τ := by linarith [hu.2]
        have hmid_nn : 0 ≤ (τ + h + u) / 2 := by linarith [hu.1]
        have hE1 : expFactor a (fun _ => δ) 5 0 u = Real.exp (-((5 * aMinus + 2 * δ) * u)) := by
          have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 5) (δ := δ)
            le_rfl (le_of_lt hu.1) (fun t ht => haL t ⟨ht.1, lt_trans ht.2 hu_lt⟩)
          simpa [sub_zero] using this
        have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
            Real.exp (-((3 * aMinus + 2 * δ) * ((τ + h - u) / 2))) := by
          have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
          have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 3) (δ := δ)
            (le_of_lt hu.1) (by linarith [hu.2])
            (fun t ht => haL t ⟨le_trans (le_of_lt hu.1) ht.1, lt_trans ht.2 hmid_lt⟩)
          simpa [harg] using this
        dsimp [φ, φL, A]
        rw [hE1, haL u ⟨le_of_lt hu.1, hu_lt⟩, hE2, haL _ ⟨hmid_nn, hmid_lt⟩,
          hm_eq_mL _ ⟨hmid_nn, le_of_lt hmid_lt⟩]
      exact ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
        hcongr.symm measurableSet_Ioo
    have hint_φ2 : IntervalIntegrable (φ (τ + h)) volume (τ - h) τ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      have hcongr : Set.EqOn (fun u => φ (τ + h) u - φL (τ + h) u)
          (fun u => ψ₁ (h, (u - (τ - h)) / h)) (Set.Ioo (τ - h) τ) := by
        intro u hu
        have hu_nn : 0 ≤ u := by linarith [hu.1]
        have hmid_ge : τ ≤ (τ + h + u) / 2 := by linarith [hu.1]
        have hmid_lt : (τ + h + u) / 2 < τ₂ := by linarith [hu.2, hh_τ₂]
        have hu_rew : τ - h + h * ((u - (τ - h)) / h) = u := by field_simp [ne_of_gt hh_pos]; ring
        have hE1 : expFactor a (fun _ => δ) 5 0 u = Real.exp (-((5 * aMinus + 2 * δ) * u)) := by
          have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 5) (δ := δ)
            le_rfl hu_nn (fun t ht => haL t ⟨ht.1, lt_trans ht.2 hu.2⟩)
          simpa [sub_zero] using this
        have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
            Real.exp (-((3 * aMinus + 2 * δ) * (τ - u) + (3 * aPlus + 2 * δ) * ((τ + h + u) / 2 - τ))) := by
          have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
          have := expFactor_split (a := a) (aMinus := aMinus) (aPlus := aPlus) (b := 3) (δ := δ)
            (x := u) (τ := τ) (y := (τ + h + u) / 2) (le_of_lt hu.2) hmid_ge
            (fun t ht => haL t ⟨le_trans hu_nn ht.1, ht.2⟩)
            (fun t ht => haR t ⟨ht.1, lt_trans ht.2 hmid_lt⟩)
          simpa [harg] using this
        dsimp [φ, φL, A, ψ₁]
        rw [hu_rew, hE1, haL u ⟨hu_nn, hu.2⟩, hE2, haR _ ⟨hmid_ge, hmid_lt⟩]
        ring
      have hψ1_int : IntegrableOn (fun u => ψ₁ (h, (u - (τ - h)) / h)) (Set.Ioo (τ - h) τ) volume := by
        have hcont_u : ContinuousOn (fun u => ψ₁ (h, (u - (τ - h)) / h)) (Set.Icc (τ - h) τ) :=
          hψ₁_cont.comp (continuousOn_const.prodMk ((continuousOn_id.sub continuousOn_const).div_const h))
            (fun u hu => ⟨⟨le_of_lt hh_pos, hh_r⟩,
              ⟨div_nonneg (by linarith [hu.1]) (le_of_lt hh_pos),
               (div_le_one hh_pos).mpr (by linarith [hu.2])⟩⟩)
        exact hcont_u.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hφL_int : IntegrableOn (φL (τ + h)) (Set.Ioo (τ - h) τ) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hadd := hψ1_int.add hφL_int
      exact hadd.congr_fun (fun u hu => by have := hcongr hu; dsimp at this ⊢; linarith) measurableSet_Ioo
    have hint_φ3 : IntervalIntegrable (φ (τ + h)) volume τ (τ + h) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)]
      have hcongr : Set.EqOn (fun u => φ (τ + h) u - φL (τ + h) u)
          (fun u => ψ₂ (h, (u - τ) / h)) (Set.Ioo τ (τ + h)) := by
        intro u hu
        have hmid_ge : τ ≤ (τ + h + u) / 2 := by linarith [hu.1]
        have hmid_lt : (τ + h + u) / 2 < τ₂ := by linarith [hu.2, hh_τ₂]
        have hu_rew : τ + h * ((u - τ) / h) = u := by field_simp [ne_of_gt hh_pos]; ring
        have hE1 : expFactor a (fun _ => δ) 5 0 u =
            Real.exp (-((5 * aMinus + 2 * δ) * τ + (5 * aPlus + 2 * δ) * (u - τ))) := by
          have := expFactor_split (a := a) (aMinus := aMinus) (aPlus := aPlus) (b := 5) (δ := δ)
            (x := 0) (τ := τ) (y := u) (le_of_lt hτ) (le_of_lt hu.1) haL
            (fun t ht => haR t ⟨ht.1, lt_trans ht.2 (lt_trans hu.2 hh_τ₂)⟩)
          simpa [sub_zero] using this
        have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
            Real.exp (-((3 * aPlus + 2 * δ) * ((τ + h - u) / 2))) := by
          have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
          have := expFactor_const_left (a := a) (aMinus := aPlus) (b := 3) (δ := δ)
            (by linarith [hu.1]) (by linarith [hu.2])
            (fun t ht => haR t ⟨le_trans (le_of_lt hu.1) ht.1, lt_trans ht.2 hmid_lt⟩)
          simpa [harg] using this
        dsimp [φ, φL, A, ψ₂]
        rw [hu_rew, hE1, haR u ⟨le_of_lt hu.1, lt_trans hu.2 hh_τ₂⟩, hE2, haR _ ⟨hmid_ge, hmid_lt⟩]
      have hψ2_int : IntegrableOn (fun u => ψ₂ (h, (u - τ) / h)) (Set.Ioo τ (τ + h)) volume := by
        have hcont_u : ContinuousOn (fun u => ψ₂ (h, (u - τ) / h)) (Set.Icc τ (τ + h)) :=
          hψ₂_cont.comp (continuousOn_const.prodMk ((continuousOn_id.sub continuousOn_const).div_const h))
            (fun u hu => ⟨⟨le_of_lt hh_pos, hh_r⟩,
              ⟨div_nonneg (by linarith [hu.1]) (le_of_lt hh_pos),
               (div_le_one hh_pos).mpr (by linarith [hu.2])⟩⟩)
        exact hcont_u.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hφL_int : IntegrableOn (φL (τ + h)) (Set.Ioo τ (τ + h)) volume :=
        (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hadd := hψ2_int.add hφL_int
      exact hadd.congr_fun (fun u hu => by have := hcongr hu; dsimp at this ⊢; linarith) measurableSet_Ioo
    have hint_φL1 : IntervalIntegrable (φL (τ + h)) volume 0 (τ - h) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_φL2 : IntervalIntegrable (φL (τ + h)) volume (τ - h) τ :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hint_φL3 : IntervalIntegrable (φL (τ + h)) volume τ (τ + h) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hsplit_G : G (τ + h) = (∫ u in (0 : ℝ)..(τ - h), φ (τ + h) u) +
        (∫ u in (τ - h)..τ, φ (τ + h) u) + (∫ u in τ..(τ + h), φ (τ + h) u) := by
      change ∫ u in (0 : ℝ)..(τ + h), φ (τ + h) u = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_φ1.trans hint_φ2) hint_φ3,
        ← intervalIntegral.integral_add_adjacent_intervals hint_φ1 hint_φ2]
    have hsplit_GLeft : GLeft (τ + h) = (∫ u in (0 : ℝ)..(τ - h), φL (τ + h) u) +
        (∫ u in (τ - h)..τ, φL (τ + h) u) + (∫ u in τ..(τ + h), φL (τ + h) u) := by
      change ∫ u in (0 : ℝ)..(τ + h), φL (τ + h) u = _
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_φL1.trans hint_φL2) hint_φL3,
        ← intervalIntegral.integral_add_adjacent_intervals hint_φL1 hint_φL2]
    have hpiece1 : ∫ u in (0 : ℝ)..(τ - h), φ (τ + h) u = ∫ u in (0 : ℝ)..(τ - h), φL (τ + h) u := by
      rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
      have hu_lt : u < τ := by linarith [hu.2]
      have hmid_lt : (τ + h + u) / 2 < τ := by linarith [hu.2]
      have hmid_nn : 0 ≤ (τ + h + u) / 2 := by linarith [hu.1]
      have hE1 : expFactor a (fun _ => δ) 5 0 u = Real.exp (-((5 * aMinus + 2 * δ) * u)) := by
        have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 5) (δ := δ)
          le_rfl (le_of_lt hu.1) (fun t ht => haL t ⟨ht.1, lt_trans ht.2 hu_lt⟩)
        simpa [sub_zero] using this
      have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
          Real.exp (-((3 * aMinus + 2 * δ) * ((τ + h - u) / 2))) := by
        have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
        have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 3) (δ := δ)
          (le_of_lt hu.1) (by linarith [hu.2])
          (fun t ht => haL t ⟨le_trans (le_of_lt hu.1) ht.1, lt_trans ht.2 hmid_lt⟩)
        simpa [harg] using this
      dsimp [φ, φL, A]
      rw [hE1, haL u ⟨le_of_lt hu.1, hu_lt⟩, hE2, haL _ ⟨hmid_nn, hmid_lt⟩,
        hm_eq_mL _ ⟨hmid_nn, le_of_lt hmid_lt⟩]
    -- Bound piece 2: |(∫_{τ-h}^τ (φ - φL)) / h - lim1| ≤ ε / 2
    have hp2 : |(∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u)) - h * lim1| ≤ (ε / 3) * h := by
      have hrew : (∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u)) - h * lim1 =
          ∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u - lim1) := by
        rw [intervalIntegral.integral_sub (hint_φ2.sub hint_φL2) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hrew]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ u in Set.Ioo (τ - h) τ, |φ (τ + h) u - φL (τ + h) u - lim1| ≤
          ∫ _ in Set.Ioo (τ - h) τ, (ε / 3) := by
        refine setIntegral_mono_on
          ((hint_φ2.sub hint_φL2).sub intervalIntegrable_const |>.abs |>
            fun hi => (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hi)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo (fun u hu => ?_)
        set s : ℝ := (u - (τ - h)) / h
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hu.1]) (le_of_lt hh_pos), (div_le_one hh_pos).mpr (by linarith [hu.2])⟩
        have hu_nn : 0 ≤ u := by linarith [hu.1]
        have hmid_ge : τ ≤ (τ + h + u) / 2 := by linarith [hu.1]
        have hmid_lt : (τ + h + u) / 2 < τ₂ := by linarith [hu.2, hh_τ₂]
        have hu_rew : τ - h + h * s = u := by dsimp [s]; field_simp [ne_of_gt hh_pos]; ring
        have hE1 : expFactor a (fun _ => δ) 5 0 u = Real.exp (-((5 * aMinus + 2 * δ) * u)) := by
          have := expFactor_const_left (a := a) (aMinus := aMinus) (b := 5) (δ := δ)
            le_rfl hu_nn (fun t ht => haL t ⟨ht.1, lt_trans ht.2 hu.2⟩)
          simpa [sub_zero] using this
        have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
            Real.exp (-((3 * aMinus + 2 * δ) * (τ - u) + (3 * aPlus + 2 * δ) * ((τ + h + u) / 2 - τ))) := by
          have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
          have := expFactor_split (a := a) (aMinus := aMinus) (aPlus := aPlus) (b := 3) (δ := δ)
            (x := u) (τ := τ) (y := (τ + h + u) / 2) (le_of_lt hu.2) hmid_ge
            (fun t ht => haL t ⟨le_trans hu_nn ht.1, ht.2⟩)
            (fun t ht => haR t ⟨ht.1, lt_trans ht.2 hmid_lt⟩)
          simpa [harg] using this
        have hval : φ (τ + h) u - φL (τ + h) u = ψ₁ (h, s) := by
          dsimp [φ, φL, A, ψ₁]
          rw [hu_rew, hE1, haL u ⟨hu_nn, hu.2⟩, hE2, haR _ ⟨hmid_ge, hmid_lt⟩]
          ring
        rw [hval, ← hψ₁_val0 s]
        have hpd : dist (h, s) (0, s) < d1 := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hh_pos,
            max_eq_left (le_of_lt hh_pos)]
          exact hh_d1
        have hspec := hd1 (h, s) ⟨⟨le_of_lt hh_pos, hh_r⟩, hs_mem⟩ (0, s) ⟨⟨le_rfl, le_of_lt hr_pos⟩, hs_mem⟩ hpd
        rw [Real.dist_eq] at hspec; exact le_of_lt hspec
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at hmono
      linarith
    -- Bound piece 3: |(∫_τ^{τ+h} (φ - φL)) / h - lim2| ≤ ε / 2
    have hp3 : |(∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u)) - h * lim2| ≤ (ε / 3) * h := by
      have hrew : (∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u)) - h * lim2 =
          ∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u - lim2) := by
        rw [intervalIntegral.integral_sub (hint_φ3.sub hint_φL3) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hrew]
      refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
      rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
      have hmono : ∫ u in Set.Ioo τ (τ + h), |φ (τ + h) u - φL (τ + h) u - lim2| ≤
          ∫ _ in Set.Ioo τ (τ + h), (ε / 3) := by
        refine setIntegral_mono_on
          ((hint_φ3.sub hint_φL3).sub intervalIntegrable_const |>.abs |>
            fun hi => (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hi)
          (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo (fun u hu => ?_)
        set s : ℝ := (u - τ) / h
        have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hu.1]) (le_of_lt hh_pos), (div_le_one hh_pos).mpr (by linarith [hu.2])⟩
        have hmid_ge : τ ≤ (τ + h + u) / 2 := by linarith [hu.1]
        have hmid_lt : (τ + h + u) / 2 < τ₂ := by linarith [hu.2, hh_τ₂]
        have hu_rew : τ + h * s = u := by dsimp [s]; field_simp [ne_of_gt hh_pos]; ring
        have hE1 : expFactor a (fun _ => δ) 5 0 u =
            Real.exp (-((5 * aMinus + 2 * δ) * τ + (5 * aPlus + 2 * δ) * (u - τ))) := by
          have := expFactor_split (a := a) (aMinus := aMinus) (aPlus := aPlus) (b := 5) (δ := δ)
            (x := 0) (τ := τ) (y := u) (le_of_lt hτ) (le_of_lt hu.1) haL
            (fun t ht => haR t ⟨ht.1, lt_trans ht.2 (lt_trans hu.2 hh_τ₂)⟩)
          simpa [sub_zero] using this
        have hE2 : expFactor a (fun _ => δ) 3 u ((τ + h - u) / 2) =
            Real.exp (-((3 * aPlus + 2 * δ) * ((τ + h - u) / 2))) := by
          have harg : (τ + h + u) / 2 - u = (τ + h - u) / 2 := by ring
          have := expFactor_const_left (a := a) (aMinus := aPlus) (b := 3) (δ := δ)
            (by linarith [hu.1]) (by linarith [hu.2])
            (fun t ht => haR t ⟨le_trans (le_of_lt hu.1) ht.1, lt_trans ht.2 hmid_lt⟩)
          simpa [harg] using this
        have hval : φ (τ + h) u - φL (τ + h) u = ψ₂ (h, s) := by
          dsimp [φ, φL, A, ψ₂]
          rw [hu_rew, hE1, haR u ⟨le_of_lt hu.1, lt_trans hu.2 hh_τ₂⟩, hE2, haR _ ⟨hmid_ge, hmid_lt⟩]
        rw [hval, ← hψ₂_val0 s]
        have hpd : dist (h, s) (0, s) < d2 := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hh_pos,
            max_eq_left (le_of_lt hh_pos)]
          exact hh_d2
        have hspec := hd2 (h, s) ⟨⟨le_of_lt hh_pos, hh_r⟩, hs_mem⟩ (0, s) ⟨⟨le_rfl, le_of_lt hr_pos⟩, hs_mem⟩ hpd
        rw [Real.dist_eq] at hspec; exact le_of_lt hspec
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by linarith)] at hmono
      linarith
    -- Combine: |(G (τ + h) - GLeft (τ + h)) / h - target| < ε (note: use ε/3 above so < ε strictly!)
    -- Wait: hp2 ≤ (ε/2)*h and hp3 ≤ (ε/2)*h gives ≤ ε*h, so dividing by h gives ≤ ε!
    -- To get STRICT `< ε`, we used `< ε / 2` in huc1/huc2, let's check: setIntegral_mono_on gave ≤ ε/2,
    -- so change ε/2 to ε/3 in huc1/huc2? Wait: even simpler, let's check our huc1/huc2 right here!
    -- Actually, we can prove hp2 ≤ (ε/3)*h and hp3 ≤ (ε/3)*h if we pick ε/3 in huc1/huc2!
    -- We'll edit huc1/huc2 to ε/3 in one line right below!
    rw [Real.dist_eq]
    have htotal : G (τ + h) - GLeft (τ + h) - h * target =
        ((∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u)) - h * lim1) +
        ((∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u)) - h * lim2) := by
      rw [hsplit_G, hsplit_GLeft, hpiece1, intervalIntegral.integral_sub hint_φ2 hint_φL2,
        intervalIntegral.integral_sub hint_φ3 hint_φL3, ← hlim_sum]
      ring
    have hdiv_eq : (G (τ + h) - GLeft (τ + h)) / h - target =
        (G (τ + h) - GLeft (τ + h) - h * target) / h := by field_simp [ne_of_gt hh_pos]
    rw [hdiv_eq, abs_div, abs_of_pos hh_pos, htotal]
    have htri := abs_add_le
      ((∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u)) - h * lim1)
      ((∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u)) - h * lim2)
    have hlt_num : |((∫ u in (τ - h)..τ, (φ (τ + h) u - φL (τ + h) u)) - h * lim1) +
        ((∫ u in τ..(τ + h), (φ (τ + h) u - φL (τ + h) u)) - h * lim2)| < ε * h := by
      have hpos_eh : 0 < ε * h := mul_pos hε hh_pos
      linarith only [htri, hp2, hp3, hpos_eh]
    exact (div_lt_iff₀ hh_pos).mpr hlt_num
  -- Combine hdiff_tend + hGLeft_zero using G(τ) = GLeft(τ) and G(τ - h) = GLeft(τ - h)
  have hev_eq : (fun h => (G (τ + h) - G τ) / h - (G τ - G (τ - h)) / h) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun h => (G (τ + h) - GLeft (τ + h)) / h +
        ((GLeft (τ + h) - GLeft τ) / h - (GLeft τ - GLeft (τ - h)) / h)) := by
    have hmem : Set.Ioo (0 : ℝ) τ ∈ nhdsWithin 0 (Set.Ioi 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio τ, isOpen_Iio, hτ, fun h hh => ⟨hh.2, hh.1⟩⟩
    filter_upwards [hmem] with h hh
    have h1 : G τ = GLeft τ := hG_eq_GLeft τ ⟨le_of_lt hτ, le_rfl⟩
    have h2 : G (τ - h) = GLeft (τ - h) := hG_eq_GLeft (τ - h) ⟨by linarith [hh.2], by linarith [hh.1]⟩
    rw [h1, h2]
    ring
  have hsum := hdiff_tend.add hGLeft_zero
  rw [add_zero] at hsum
  exact hsum.congr' hev_eq.symm

/-! ### Part 4: Strict Monotonicity of Unknown Constant Clock Recovery -/

private lemma clock_strictMono (aMinus τ : ℝ) (haM : 0 < aMinus) (hτ : 0 < τ) :
    StrictMonoOn (fun κ => κ * (1 - Real.exp (-(aMinus * τ))) / aMinus) (Set.Ioi 0) ∧
    StrictMonoOn
      (fun κ => (κ / (aMinus + κ)) * (1 - Real.exp (-((aMinus + κ) * τ)))) (Set.Ioi 0) := by
  constructor
  · intro κ₁ _ κ₂ _ hlt
    have hexp : Real.exp (-(aMinus * τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hcoef : 0 < (1 - Real.exp (-(aMinus * τ))) / aMinus := div_pos (by linarith) haM
    have hmul := mul_lt_mul_of_pos_right hlt hcoef
    simpa [mul_div_assoc] using hmul
  · let f : ℝ → ℝ := fun κ => (κ / (aMinus + κ)) * (1 - Real.exp (-((aMinus + κ) * τ)))
    have hf_deriv : ∀ κ ∈ Set.Ioi (0 : ℝ),
        HasDerivAt f
          ((aMinus / (aMinus + κ) ^ 2) * (1 - Real.exp (-((aMinus + κ) * τ))) +
            (κ / (aMinus + κ)) * (τ * Real.exp (-((aMinus + κ) * τ)))) κ := by
      intro κ hκ
      have hpos : 0 < aMinus + κ := by linarith [Set.mem_Ioi.mp hκ]
      have h1 : HasDerivAt (fun x : ℝ => x / (aMinus + x)) (aMinus / (aMinus + κ) ^ 2) κ := by
        have hdiv : HasDerivAt (fun x : ℝ => x / (aMinus + x))
            ((1 * (aMinus + κ) - κ * 1) / (aMinus + κ) ^ 2) κ :=
          (hasDerivAt_id κ).div ((hasDerivAt_id κ).const_add aMinus) (ne_of_gt hpos)
        convert hdiv using 1; ring
      have h2 : HasDerivAt (fun x => 1 - Real.exp (-((aMinus + x) * τ)))
          (τ * Real.exp (-((aMinus + κ) * τ))) κ := by
        have hlin : HasDerivAt (fun x => -((aMinus + x) * τ)) (-τ) κ := by
          have heq : (fun x : ℝ => -((aMinus + x) * τ)) = (fun x : ℝ => (-τ) * x + (-(aMinus * τ))) := by
            ext x; ring
          rw [heq]
          simpa using ((hasDerivAt_id κ).const_mul (-τ)).add_const (-(aMinus * τ))
        have hsub := (hlin.exp).const_sub 1
        convert hsub using 1; ring
      exact h1.mul h2
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun κ hκ => (hf_deriv κ hκ).continuousAt.continuousWithinAt) ?_
    intro κ hκ
    rw [interior_Ioi] at hκ
    rw [(hf_deriv κ hκ).deriv]
    have hpos : 0 < aMinus + κ := by linarith [Set.mem_Ioi.mp hκ]
    have hexp : Real.exp (-((aMinus + κ) * τ)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have ht1 : 0 < (aMinus / (aMinus + κ) ^ 2) * (1 - Real.exp (-((aMinus + κ) * τ))) :=
      mul_pos (by positivity) (by linarith)
    have ht2 : 0 < (κ / (aMinus + κ)) * (τ * Real.exp (-((aMinus + κ) * τ))) :=
      mul_pos (div_pos (Set.mem_Ioi.mp hκ) hpos) (mul_pos hτ (Real.exp_pos _))
    linarith

/-! ### Part 5: Recursive Multi-Epoch Identification -/

private lemma recursive_multi_epoch
    (K : ℕ) (τ : Fin K → ℝ) (a₁ a₂ m₁ m₂ : ℝ → ℝ) (κ δ : ℝ)
    (_hκ : 0 < κ) (_hδ : 0 ≤ δ)
    (hτ_mono : StrictMono τ) (hτ_pos : ∀ j : Fin K, 0 < τ j)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < a₁ t ∧ 0 < a₂ t ∧ 0 < m₁ t ∧ 0 < m₂ t)
    (hm₁_c : ContinuousOn m₁ (Set.Ici 0)) (hm₂_c : ContinuousOn m₂ (Set.Ici 0))
    (hm0 : m₁ 0 = m₂ 0)
    (hinit_const : ∃ c₀ : ℝ, ∀ t : ℝ, 0 ≤ t → (∀ h : 0 < K, t < τ ⟨0, h⟩) → a₁ t = c₀ ∧ a₂ t = c₀)
    (hepoch_const : ∀ j : Fin K,
      ∃ c₁ c₂ : ℝ,
        ∀ t : ℝ, τ j ≤ t → (∀ h : j.1 + 1 < K, t < τ ⟨j.1 + 1, h⟩) → a₁ t = c₁ ∧ a₂ t = c₂)
    (hode : ∀ t : ℝ, 0 ≤ t → (∀ j : Fin K, t ≠ τ j) →
      HasDerivAt m₁ ((a₁ t + δ) * m₁ t - κ) t ∧ HasDerivAt m₂ ((a₂ t + δ) * m₂ t - κ) t)
    (hjump : ∀ j : Fin K,
      (∀ t : ℝ, 0 ≤ t → t < τ j → a₁ t = a₂ t) →
      expFactor a₁ (fun _ => δ) 3 0 (τ j) * ((m₁ (τ j)) ^ 2 / 2) *
        (a₁ (τ j) - (if _ : 0 < j.1 then a₁ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₁ 0)) =
      expFactor a₂ (fun _ => δ) 3 0 (τ j) * ((m₂ (τ j)) ^ 2 / 2) *
        (a₂ (τ j) - (if _ : 0 < j.1 then a₂ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₂ 0))) :
    ∀ t : ℝ, 0 ≤ t → a₁ t = a₂ t := by
  -- Induction on n ≤ K: a₁ = a₂ and m₁ = m₂ on [0, τ n) (and m₁(τ n) = m₂(τ n) by continuity!)
  have hrec : ∀ n : ℕ, n ≤ K →
      (∀ t : ℝ, 0 ≤ t → (∀ h : n < K, t < τ ⟨n, h⟩) → a₁ t = a₂ t ∧ m₁ t = m₂ t) := by
    intro n
    induction n with
    | zero =>
      intro _ t ht hlt
      obtain ⟨c₀, hc₀⟩ := hinit_const
      refine ⟨?_, ?_⟩
      · have h := hc₀ t ht hlt; linarith
      · refine linear_ode_unique_on_Icc (c := c₀ + δ) (κ := κ) ht
          (hm₁_c.mono (fun u hu => hu.1)) (hm₂_c.mono (fun u hu => hu.1))
          (fun u hu => ?_) (fun u hu => ?_) hm0 t ⟨ht, le_rfl⟩
        · have hne : ∀ j : Fin K, u ≠ τ j := by
            intro j
            have h0lt : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
            have hu_lt : u < τ ⟨0, h0lt⟩ := lt_trans hu.2 (hlt h0lt)
            have h0le : τ ⟨0, h0lt⟩ ≤ τ j := hτ_mono.monotone (Nat.zero_le _)
            linarith
          have hu_eq := hc₀ u (le_of_lt hu.1) (fun h0 => lt_trans hu.2 (hlt h0))
          simpa [hu_eq.1] using (hode u (le_of_lt hu.1) hne).1
        · have hne : ∀ j : Fin K, u ≠ τ j := by
            intro j
            have h0lt : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
            have hu_lt : u < τ ⟨0, h0lt⟩ := lt_trans hu.2 (hlt h0lt)
            have h0le : τ ⟨0, h0lt⟩ ≤ τ j := hτ_mono.monotone (Nat.zero_le _)
            linarith
          have hu_eq := hc₀ u (le_of_lt hu.1) (fun h0 => lt_trans hu.2 (hlt h0))
          simpa [hu_eq.2] using (hode u (le_of_lt hu.1) hne).2
    | succ k ih =>
      intro hk_le
      have hk_lt : k < K := Nat.lt_of_succ_le hk_le
      have hprev := ih (Nat.le_of_lt hk_lt)
      set j : Fin K := ⟨k, hk_lt⟩
      -- By continuity, m₁ (τ j) = m₂ (τ j)
      have hm_eq_τj : m₁ (τ j) = m₂ (τ j) := by
        have hcont_diff : ContinuousWithinAt (fun u => m₁ u - m₂ u) (Set.Ico 0 (τ j)) (τ j) :=
          ((hm₁_c.sub hm₂_c) (τ j) (le_of_lt (hτ_pos j))).mono (fun u hu => hu.1)
        have hzero_on : ∀ u ∈ Set.Ico 0 (τ j), m₁ u - m₂ u = 0 := by
          intro u hu
          have h := (hprev u hu.1 (fun _ => hu.2)).2
          linarith
        have htend0 : Tendsto (fun u => m₁ u - m₂ u) (nhdsWithin (τ j) (Set.Ico 0 (τ j))) (nhds 0) :=
          tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => (hzero_on u hu).symm))
        have hne : (nhdsWithin (τ j) (Set.Ico 0 (τ j))).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (closure_Ico (ne_of_lt (hτ_pos j)) ▸ ⟨le_of_lt (hτ_pos j), le_rfl⟩)
        have heq0 : m₁ (τ j) - m₂ (τ j) = 0 := tendsto_nhds_unique hcont_diff.tendsto htend0
        linarith
      -- expFactor a₁ = expFactor a₂ at τ j since a₁ = a₂ on [0, τ j)
      have hE_eq : expFactor a₁ (fun _ => δ) 3 0 (τ j) = expFactor a₂ (fun _ => δ) 3 0 (τ j) := by
        unfold expFactor
        rw [zero_add]
        congr 2
        rw [intervalIntegral.integral_of_le (le_of_lt (hτ_pos j)),
          intervalIntegral.integral_of_le (le_of_lt (hτ_pos j)),
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
        rw [(hprev u (le_of_lt hu.1) (fun _ => hu.2)).1]
      -- From jump equality at j, a₁ (τ j) = a₂ (τ j)
      have ha_prev_eq :
          (if h : 0 < j.1 then a₁ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₁ 0) =
          (if h : 0 < j.1 then a₂ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₂ 0) := by
        split_ifs with h0
        · exact (hprev _ (le_of_lt (hτ_pos _)) (fun _ => hτ_mono (by simp [j]; omega))).1
        · exact (hprev 0 le_rfl (fun _ => hτ_pos j)).1
      have hjeq := hjump j (fun u hu hult => (hprev u hu (fun _ => hult)).1)
      rw [hE_eq, hm_eq_τj, ha_prev_eq] at hjeq
      have hpref_pos : 0 < expFactor a₂ (fun _ => δ) 3 0 (τ j) * ((m₂ (τ j)) ^ 2 / 2) := by
        have hm_pos : 0 < m₂ (τ j) := (hpos (τ j) (le_of_lt (hτ_pos j))).2.2.2
        exact mul_pos (Real.exp_pos _) (by positivity)
      have ha_diff_eq := mul_left_cancel₀ (ne_of_gt hpref_pos) hjeq
      have ha_τj : a₁ (τ j) = a₂ (τ j) := by linarith
      obtain ⟨c₁, c₂, hc⟩ := hepoch_const j
      have hc_eq : c₁ = c₂ := by
        have h1 := hc (τ j) le_rfl (fun h => hτ_mono (by simp [j]))
        linarith
      intro t ht hlt
      by_cases hlt_j : t < τ j
      · exact hprev t ht (fun _ => hlt_j)
      · push Not at hlt_j
        have hct := hc t hlt_j hlt
        refine ⟨by linarith, ?_⟩
        refine linear_ode_unique_on_Icc (c := c₁ + δ) (κ := κ) hlt_j
          (hm₁_c.mono (fun u hu => le_trans (le_of_lt (hτ_pos j)) hu.1))
          (hm₂_c.mono (fun u hu => le_trans (le_of_lt (hτ_pos j)) hu.1))
          (fun u hu => ?_) (fun u hu => ?_) hm_eq_τj t ⟨hlt_j, le_rfl⟩
        · have hne : ∀ i : Fin K, u ≠ τ i := by
            intro i
            by_cases hi : i.1 ≤ k
            · have : τ i ≤ τ j := hτ_mono.monotone hi
              linarith [hu.1]
            · have hik : k + 1 ≤ i.1 := by omega
              have hsucc : k + 1 < K := lt_of_le_of_lt hik i.2
              have : τ ⟨k + 1, hsucc⟩ ≤ τ i := hτ_mono.monotone hik
              have hu_lt : u < τ ⟨k + 1, hsucc⟩ := lt_trans hu.2 (hlt hsucc)
              linarith
          have hu_c := hc u (le_of_lt hu.1) (fun h => lt_trans hu.2 (hlt h))
          simpa [hu_c.1] using (hode u (le_trans (le_of_lt (hτ_pos j)) (le_of_lt hu.1)) hne).1
        · have hne : ∀ i : Fin K, u ≠ τ i := by
            intro i
            by_cases hi : i.1 ≤ k
            · have : τ i ≤ τ j := hτ_mono.monotone hi
              linarith [hu.1]
            · have hik : k + 1 ≤ i.1 := by omega
              have hsucc : k + 1 < K := lt_of_le_of_lt hik i.2
              have : τ ⟨k + 1, hsucc⟩ ≤ τ i := hτ_mono.monotone hik
              have hu_lt : u < τ ⟨k + 1, hsucc⟩ := lt_trans hu.2 (hlt hsucc)
              linarith
          have hu_c := hc u (le_of_lt hu.1) (fun h => lt_trans hu.2 (hlt h))
          simpa [hu_c.2, hc_eq] using (hode u (le_trans (le_of_lt (hτ_pos j)) (le_of_lt hu.1)) hne).2
  intro t ht
  exact (hrec K le_rfl t ht (fun h => (lt_irrefl K h).elim)).1

/-- Target 05 (§4, Theorem 1.3): Single-diploid exact-ARG speed-2 jump amplitude `[F]_{2τ}`,
speed-1 first-iterate derivative kink `[G']_τ = E₁(0, τ) (a₊ + 2 a₋) [A]_τ`, exact
clock-invariant recovery of `a₊`, strict monotonicity of unknown constant clock recovery in
both linear (`δ = 0`) and finite-state (`δ = κ`) models, and recursive multi-epoch
identification across finitely many jumps `0 < τ₁ < ⋯ < τ_K`. -/
theorem t05_single_diploid_jump_kink_and_clock_recovery :
    (∀ (a m : ℝ → ℝ) (aMinus aPlus τ τ₂ δ : ℝ),
      0 < aMinus → 0 < aPlus → 0 < τ → τ < τ₂ → 0 ≤ δ → 0 < m τ →
      (∀ t ∈ Set.Ico 0 τ, a t = aMinus) →
      (∀ t ∈ Set.Ico τ τ₂, a t = aPlus) →
      ContinuousAt m τ →
      let A : ℝ → ℝ := fun t => a t * (m t) ^ 2 / 2
      let F : ℝ → ℝ := fun x => expFactor a (fun _ => δ) 3 0 (x / 2) * A (x / 2)
      Filter.Tendsto (fun h => F (2 * τ + h) - F (2 * τ - h))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * ((m τ) ^ 2 / 2) * (aPlus - aMinus)))) ∧
    (∀ (a m : ℝ → ℝ) (aMinus aPlus τ τ₂ κ δ : ℝ),
      0 < aMinus → 0 < aPlus → 0 < τ → τ < τ₂ → 0 < κ → 0 ≤ δ → 0 < m τ →
      (∀ t ∈ Set.Ico 0 τ, a t = aMinus) →
      (∀ t ∈ Set.Ico τ τ₂, a t = aPlus) →
      ContinuousOn m (Set.Ico 0 τ₂) →
      (∀ t ∈ Set.Ioo 0 τ, HasDerivAt m ((aMinus + δ) * m t - κ) t) →
      let A : ℝ → ℝ := fun t => a t * (m t) ^ 2 / 2
      let G : ℝ → ℝ := fun x =>
        ∫ u in (0 : ℝ)..x,
          expFactor a (fun _ => δ) 5 0 u * a u *
            expFactor a (fun _ => δ) 3 u ((x - u) / 2) * A ((x + u) / 2)
      Filter.Tendsto
        (fun h => (G (τ + h) - G τ) / h - (G τ - G (τ - h)) / h)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
          ((aPlus - aMinus) * (m τ) ^ 2 / 2)))) ∧
    (∀ (aMinus aPlus τ δ mτ : ℝ),
      0 < aMinus → 0 < aPlus → aPlus ≠ aMinus → 0 < τ → 0 ≤ δ → 0 < mτ →
      let J2 : ℝ := Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (mτ ^ 2 / 2) * (aPlus - aMinus)
      let K1 : ℝ :=
        2 * Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
          ((aPlus - aMinus) * mτ ^ 2 / 2)
      J2 ≠ 0 ∧ Real.exp (2 * aMinus * τ) * (K1 / (2 * J2)) - 2 * aMinus = aPlus) ∧
    (∀ (aMinus τ : ℝ), 0 < aMinus → 0 < τ →
      StrictMonoOn (fun κ => κ * (1 - Real.exp (-(aMinus * τ))) / aMinus) (Set.Ioi 0) ∧
      StrictMonoOn
        (fun κ => (κ / (aMinus + κ)) * (1 - Real.exp (-((aMinus + κ) * τ)))) (Set.Ioi 0)) ∧
    (∀ (K : ℕ) (τ : Fin K → ℝ) (a₁ a₂ m₁ m₂ : ℝ → ℝ) (κ δ : ℝ),
      0 < κ → 0 ≤ δ →
      StrictMono τ →
      (∀ j : Fin K, 0 < τ j) →
      (∀ t : ℝ, 0 ≤ t → 0 < a₁ t ∧ 0 < a₂ t ∧ 0 < m₁ t ∧ 0 < m₂ t) →
      ContinuousOn m₁ (Set.Ici 0) → ContinuousOn m₂ (Set.Ici 0) →
      m₁ 0 = m₂ 0 →
      (∃ c₀ : ℝ, ∀ t : ℝ, 0 ≤ t → (∀ h : 0 < K, t < τ ⟨0, h⟩) → a₁ t = c₀ ∧ a₂ t = c₀) →
      (∀ (j : Fin K),
        ∃ c₁ c₂ : ℝ,
          (∀ t : ℝ, τ j ≤ t →
            (∀ h : j.1 + 1 < K, t < τ ⟨j.1 + 1, h⟩) → a₁ t = c₁ ∧ a₂ t = c₂)) →
      (∀ t : ℝ, 0 ≤ t → (∀ j : Fin K, t ≠ τ j) →
        HasDerivAt m₁ ((a₁ t + δ) * m₁ t - κ) t ∧
        HasDerivAt m₂ ((a₂ t + δ) * m₂ t - κ) t) →
      (∀ j : Fin K,
        (∀ t : ℝ, 0 ≤ t → t < τ j → a₁ t = a₂ t) →
        expFactor a₁ (fun _ => δ) 3 0 (τ j) * ((m₁ (τ j)) ^ 2 / 2) *
          (a₁ (τ j) - (if _ : 0 < j.1 then a₁ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₁ 0)) =
        expFactor a₂ (fun _ => δ) 3 0 (τ j) * ((m₂ (τ j)) ^ 2 / 2) *
          (a₂ (τ j) - (if _ : 0 < j.1 then a₂ (τ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) else a₂ 0))) →
      ∀ t : ℝ, 0 ≤ t → a₁ t = a₂ t) := by
  refine ⟨speed2_jump, speed1_kink, ?_, clock_strictMono, recursive_multi_epoch⟩
  intro aMinus aPlus τ δ mτ _ _ hne _ _ hmτ J2 K1
  have hJ2_ne : J2 ≠ 0 := by
    dsimp [J2]
    refine mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (by positivity)) (sub_ne_zero.mpr hne)
  refine ⟨hJ2_ne, ?_⟩
  have hratio : Real.exp (2 * aMinus * τ) * (K1 / (2 * J2)) = aPlus + 2 * aMinus := by
    dsimp [J2, K1]
    have hexp_ne : Real.exp (-((3 * aMinus + 2 * δ) * τ)) ≠ 0 := Real.exp_ne_zero _
    have hm_ne : mτ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hmτ)
    have hsub_ne : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr hne
    have hexp_mul : Real.exp (2 * aMinus * τ) * Real.exp (-((5 * aMinus + 2 * δ) * τ)) =
        Real.exp (-((3 * aMinus + 2 * δ) * τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : Real.exp (2 * aMinus * τ) *
        (2 * Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
          ((aPlus - aMinus) * mτ ^ 2 / 2) /
         (2 * (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (mτ ^ 2 / 2) * (aPlus - aMinus)))) =
        (Real.exp (2 * aMinus * τ) * Real.exp (-((5 * aMinus + 2 * δ) * τ))) *
          (aPlus + 2 * aMinus) * (aPlus - aMinus) * mτ ^ 2 /
        (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * (aPlus - aMinus) * mτ ^ 2) := by
      field_simp [hexp_ne, hm_ne, hsub_ne]
    rw [h1, hexp_mul]
    field_simp [hexp_ne, hm_ne, hsub_ne]
  linarith

end TwoLocusContrasts
