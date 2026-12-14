/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# Two-Locus Contrasts Identify Population History and Time-Varying Mutation Rates

Zero-custom-definition (`definition_names: []`) standalone pure-Mathlib specification of all six
main theorems of *Two-Locus Contrasts Uniquely Identify Population History and Time-Varying
Mutation Rates* (Zenodo Concept DOI `10.5281/zenodo.25174904`, Hexagon
`https://hexagonmath.org/2612.01928`):

1. **Theorem 1.1 (Global Nonparametric Two-Diploid Causal Identifiability):** Laplace transform
   uniqueness on arithmetic grids `{k r₀}` and open intervals `(r₁, r₂)`, and global causal
   uniqueness of continuous positive coalescence rates `a(t)` from the 4-carrier inward-characteristic
   transport system and Laplace data at `t = 0`.
2. **Theorem 1.2 (Variable-Clock Gauge Elimination & `C⁰` Constant-Clock Recovery):** Six-field
   `(U, J)` gauge-invariant (`δ`-free) causal uniqueness of `a(t)` on `[0, T]` and exact `C⁰`
   derivative-free integral limit Eq. (3.7) uniquely recovering an unknown constant mutation clock
   `κ > 0`.
3. **Theorem 1.3 (Single-Diploid Exact-ARG Speed-2 Jump & Speed-1 Derivative Kink Recovery):**
   Exact speed-2 jump `[F]_{2τ}` and speed-1 first-iterate derivative kink `[G']_τ` whose ratio
   recovers `a_+` clock-invariantly across discontinuities.
4. **Theorem 1.4 (Pairwise SMC Conserved-Orbit Ambiguity vs. Exact-ARG `6/5` Separation):**
   Global existence of the smooth globally bounded Lotka–Volterra conserved-orbit family `(X_c, v_c)`
   collapsing the entire pairwise SMC observable onto `(m_c(0) = 1, (2r + 1)^{-1})` for all
   `c > 0`, paired with the exact Kingman-ARG first-variation derivative `∂_c H_c'(0⁺)|_{c=1} = 6/5`
   breaking the SMC ambiguity for every `c ≠ 1` near `1`.
5. **Theorem 1.5 (All-`n` Single-Locus Moment Invariance vs. Exact-ARG `12 ε γ` Separation):**
   Existence of smooth strictly decreasing bounded positive histories `F_+, F_- ∈ C^∞([0, ∞))`
   matching all single-locus first moments `L[F](b_j)` (`j ≥ 2`) and all ordered second moments
   `I_{i,j}[F]` (`i ≥ j ≥ 2`) across every sample size `n ≥ 2`, while separated by
   `J(F_-) - J(F_+) ≥ 12 ε γ > 0` on the single same-pair exact-ARG curve.
6. **Theorem 1.6 & Lemmas 7.1–7.2 (Minimax Stability & Lower-Bound Geometry):** Complex
   rational-tail Gershgorin lower bound `‖det(r D + 2δ I - a_* B)‖ ≥ a_min³ / 4` on
   `Re(r) ≥ -a_min / 4`, two-sided 6th-power Jackson kernel normalization/moment bounds, exact
   minimax upper-bound rate balancing `O(max{M^{-s}, (log L / L)^s})`, and disjoint `C^s`
   constant-tail bump families with `2 c_b q^{-s}` antipodal separation.

Scope boundary: stochastic Kingman ARG derivation, full `S²` spherical-harmonic commutation, and
general-dimension Borsuk–Ulam remain outside this standalone pure-Mathlib target.
-/

@[expose] public section

namespace TwoLocusContrastsTarget

open scoped BigOperators Matrix

theorem two_locus_contrasts_core_theorems :
    let matB : Matrix (Fin 3) (Fin 3) ℝ := !![-2, 4, 0; 0, -5, 1; 1, 4, -3]
    let speed : Fin 3 → ℝ := ![0, 1, 2]
    let laplace : (ℝ → ℝ) → ℝ → ℝ := fun g z => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(z * x)) * g x
    let expFac : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ :=
      fun a δ b t u => Real.exp (-(∫ v in t..(t + u), (b * a v + 2 * δ v)))
    -- (1) Theorem 1.1: Laplace uniqueness & global nonparametric two-diploid causal identifiability
    ((∀ (w₁ w₂ : ℝ → ℝ) (C c r₀ : ℝ), 0 < c → 0 < r₀ →
        ContinuousOn w₁ (Set.Ici 0) → ContinuousOn w₂ (Set.Ici 0) →
        (∀ x : ℝ, 0 ≤ x → |w₁ x| ≤ C * Real.exp (-(c * x)) ∧ |w₂ x| ≤ C * Real.exp (-(c * x))) →
        (∀ k : ℕ, laplace w₁ (((k : ℝ) + 1) * r₀) = laplace w₂ (((k : ℝ) + 1) * r₀)) →
        ∀ x : ℝ, 0 ≤ x → w₁ x = w₂ x) ∧
     (∀ (a₁ a₂ m₁ m₂ : ℝ → ℝ) (w₁ w₂ : Fin 3 → ℝ → ℝ → ℝ) (κ δ amin amax mmin C c : ℝ),
        0 < κ → 0 ≤ δ → 0 < amin → amin ≤ amax → 0 < mmin → 0 < c →
        ContinuousOn a₁ (Set.Ici 0) → ContinuousOn a₂ (Set.Ici 0) →
        ContinuousOn m₁ (Set.Ici 0) → ContinuousOn m₂ (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t →
          amin ≤ a₁ t ∧ a₁ t ≤ amax ∧ amin ≤ a₂ t ∧ a₂ t ≤ amax ∧
          mmin ≤ m₁ t ∧ mmin ≤ m₂ t ∧
          HasDerivAt m₁ ((a₁ t + δ) * m₁ t - κ) t ∧
          HasDerivAt m₂ ((a₂ t + δ) * m₂ t - κ) t) →
        (∀ i : Fin 3,
          ContinuousOn (fun p : ℝ × ℝ => w₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
          ContinuousOn (fun p : ℝ × ℝ => w₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
        (∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
          |w₁ i t x| ≤ C * Real.exp (-(c * x)) ∧ |w₂ i t x| ≤ C * Real.exp (-(c * x)) ∧
          w₁ i t x = w₁ i 0 (x + speed i * t) +
            ∫ s in (0 : ℝ)..t,
              (2 * δ * w₁ i s (x + speed i * (t - s)) -
                a₁ s * ∑ j : Fin 3, matB i j * w₁ j s (x + speed i * (t - s))) ∧
          w₂ i t x = w₂ i 0 (x + speed i * t) +
            ∫ s in (0 : ℝ)..t,
              (2 * δ * w₂ i s (x + speed i * (t - s)) -
                a₂ s * ∑ j : Fin 3, matB i j * w₂ j s (x + speed i * (t - s)))) →
        (∀ t : ℝ, 0 ≤ t →
          w₁ 0 t 0 = 0 ∧ w₁ 1 t 0 = 0 ∧ 2 * w₁ 2 t 0 = a₁ t * (m₁ t) ^ 2 ∧
          w₂ 0 t 0 = 0 ∧ w₂ 1 t 0 = 0 ∧ 2 * w₂ 2 t 0 = a₂ t * (m₂ t) ^ 2) →
        m₁ 0 = m₂ 0 →
        ((∃ r₀ : ℝ, 0 < r₀ ∧
            ∀ i : Fin 3, ∀ k : ℕ,
              laplace (w₁ i 0) (((k : ℝ) + 1) * r₀) = laplace (w₂ i 0) (((k : ℝ) + 1) * r₀)) ∨
         (∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧
            ∀ i : Fin 3, ∀ r ∈ Set.Ioo r₁ r₂, laplace (w₁ i 0) r = laplace (w₂ i 0) r)) →
        ∀ t : ℝ, 0 ≤ t → a₁ t = a₂ t)) ∧
    -- (2) Theorem 1.2: Six-field gauge-invariant causal uniqueness & C⁰ constant-clock integral limit
    ((∀ (a₁ a₂ : ℝ → ℝ) (U₁ U₂ J₁ J₂ : Fin 3 → ℝ → ℝ → ℝ) (amin amax umin B T : ℝ),
        0 < amin → amin ≤ amax → 0 < umin → 0 ≤ B → 0 ≤ T →
        ContinuousOn a₁ (Set.Ici 0) → ContinuousOn a₂ (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → amin ≤ a₁ t ∧ a₁ t ≤ amax ∧ amin ≤ a₂ t ∧ a₂ t ≤ amax) →
        (∀ i : Fin 3,
          ContinuousOn (fun p : ℝ × ℝ => U₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
          ContinuousOn (fun p : ℝ × ℝ => U₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
          ContinuousOn (fun p : ℝ × ℝ => J₁ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) ∧
          ContinuousOn (fun p : ℝ × ℝ => J₂ i p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0)) →
        (∀ i : Fin 3, ∀ t x : ℝ, 0 ≤ t → 0 ≤ x →
          |U₁ i t x| ≤ B ∧ |U₂ i t x| ≤ B ∧ |J₁ i t x| ≤ B ∧ |J₂ i t x| ≤ B ∧
          U₁ i t x = U₁ i 0 (x + speed i * t) -
            ∫ s in (0 : ℝ)..t, a₁ s * ∑ j : Fin 3, matB i j * U₁ j s (x + speed i * (t - s)) ∧
          U₂ i t x = U₂ i 0 (x + speed i * t) -
            ∫ s in (0 : ℝ)..t, a₂ s * ∑ j : Fin 3, matB i j * U₂ j s (x + speed i * (t - s)) ∧
          J₁ i t x = J₁ i 0 (x + speed i * t) -
            ∫ s in (0 : ℝ)..t, a₁ s * ∑ j : Fin 3, matB i j * J₁ j s (x + speed i * (t - s)) ∧
          J₂ i t x = J₂ i 0 (x + speed i * t) -
            ∫ s in (0 : ℝ)..t, a₂ s * ∑ j : Fin 3, matB i j * J₂ j s (x + speed i * (t - s))) →
        (∀ t ∈ Set.Icc 0 T,
          umin ≤ U₁ 2 t 0 ∧ umin ≤ U₂ 2 t 0 ∧
          J₁ 1 t 0 = a₁ t * U₁ 2 t 0 ∧ J₂ 1 t 0 = a₂ t * U₂ 2 t 0) →
        (∀ i : Fin 3, ∀ x ∈ Set.Icc 0 (2 * T), U₁ i 0 x = U₂ i 0 x ∧ J₁ i 0 x = J₂ i 0 x) →
        ∀ t ∈ Set.Icc 0 T, a₁ t = a₂ t) ∧
     (∀ (a m F₀ G₀ : ℝ → ℝ) (κ δ C₁ C₂ : ℝ),
        0 < κ → 0 ≤ δ → 0 < a 0 → 0 < m 0 →
        ContinuousOn a (Set.Ici 0) → ContinuousOn m (Set.Ici 0) →
        ContinuousOn F₀ (Set.Icc 0 2) →
        (∀ t : ℝ, 0 ≤ t → HasDerivAt m ((a t + δ) * m t - κ) t) →
        (∀ x ∈ Set.Ioo (0 : ℝ) 1,
          |G₀ x - ∫ u in (0 : ℝ)..x, a u * Real.exp (-(2 * ∫ v in (0 : ℝ)..u, a v)) * F₀ (x + u)| ≤
            C₁ * x ^ 3) →
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          |F₀ (2 * u) - expFac a (fun _ => δ) 3 0 u * (a u * (m u) ^ 2 / 2)| ≤ C₂ * u ^ 2) →
        Filter.Tendsto
          (fun x => (G₀ x - (2 / (m 0) ^ 2) * ∫ u in (0 : ℝ)..x, F₀ (2 * u) * F₀ (x + u)) / x ^ 2)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (((a 0 * (m 0) ^ 2 / 2) ^ 2 / (m 0) ^ 2) * (2 * κ / m 0 - a 0))))) ∧
    -- (3) Theorem 1.3: Single-diploid speed-2 jump [F]_{2τ} and speed-1 derivative kink [G']_τ
    (∀ (a m : ℝ → ℝ) (aMinus aPlus τ τ₂ κ δ : ℝ),
      0 < aMinus → 0 < aPlus → 0 < τ → τ < τ₂ → 0 < κ → 0 ≤ δ → 0 < m τ →
      (∀ t ∈ Set.Ico 0 τ, a t = aMinus) →
      (∀ t ∈ Set.Ico τ τ₂, a t = aPlus) →
      ContinuousOn m (Set.Ico 0 τ₂) →
      (∀ t ∈ Set.Ioo 0 τ, HasDerivAt m ((aMinus + δ) * m t - κ) t) →
      let A : ℝ → ℝ := fun t => a t * (m t) ^ 2 / 2
      let F : ℝ → ℝ := fun x => expFac a (fun _ => δ) 3 0 (x / 2) * A (x / 2)
      let G : ℝ → ℝ := fun x =>
        ∫ u in (0 : ℝ)..x,
          expFac a (fun _ => δ) 5 0 u * a u * expFac a (fun _ => δ) 3 u ((x - u) / 2) *
            A ((x + u) / 2)
      Filter.Tendsto (fun h => F (2 * τ + h) - F (2 * τ - h))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-((3 * aMinus + 2 * δ) * τ)) * ((m τ) ^ 2 / 2) * (aPlus - aMinus))) ∧
      Filter.Tendsto
        (fun h => (G (τ + h) - G τ) / h - (G τ - G (τ - h)) / h)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (Real.exp (-((5 * aMinus + 2 * δ) * τ)) * (aPlus + 2 * aMinus) *
          ((aPlus - aMinus) * (m τ) ^ 2 / 2)))) ∧
    -- (4) Theorem 1.4: Pairwise SMC conserved-orbit ambiguity vs. exact-ARG 6/5 separation
    ((∀ c : ℝ, 0 < c →
        ∃ X v : ℝ → ℝ,
          (∀ t : ℝ, HasDerivAt X (X t * (1 - v t)) t ∧
            HasDerivAt v ((v t) ^ 2 * (1 - 1 / X t)) t) ∧
          X 0 = c ∧ v 0 = c ∧
          (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, lo ≤ X t ∧ X t ≤ hi ∧ lo ≤ v t ∧ v t ≤ hi) ∧
          let a : ℝ → ℝ := fun t => v t / X t
          let p : ℝ → ℝ := fun t => X t * v t * Real.exp (-t) / c ^ 2
          let m : ℝ → ℝ := fun t => c / v t
          p 0 = 1 ∧ m 0 = 1 ∧ HasDerivAt a (2 * (c - 1)) 0 ∧
          (∀ t : ℝ, HasDerivAt p (-(a t) * p t) t ∧ HasDerivAt m (a t * m t - c) t) ∧
          (∀ r : ℝ, 0 ≤ r →
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(2 * r * t)) * (p t * a t * (m t) ^ 2) =
              1 / (2 * r + 1))) ∧
     (∃ X v : ℝ → ℝ → ℝ,
        (∀ c : ℝ, 0 < c →
          (∀ t : ℝ, HasDerivAt (X c) (X c t * (1 - v c t)) t ∧
            HasDerivAt (v c) ((v c t) ^ 2 * (1 - 1 / X c t)) t) ∧
          X c 0 = c ∧ v c 0 = c ∧ ∀ t : ℝ, 0 < X c t ∧ 0 < v c t) ∧
        let argHPrime : ℝ → ℝ := fun c =>
          1 / 4 + 2 * ∫ t in Set.Ioi (0 : ℝ),
            Real.exp (-t) * ((X c t * v c t * Real.exp (-t) / c ^ 2) * (v c t / X c t) ^ 2)
        argHPrime 1 = 5 / 4 ∧
        HasDerivAt argHPrime (6 / 5) 1 ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ c : ℝ, 0 < |c - 1| → |c - 1| < δ → argHPrime c ≠ argHPrime 1)) ∧
    -- (5) Theorem 1.5: All-n single-locus moment invariance vs. exact-ARG 12 ε γ separation
    (let coalRate : ℕ → ℝ := fun k => (k : ℝ) * ((k : ℝ) - 1) / 2
     let argSlope : (ℝ → ℝ) → ℝ := fun F =>
       2 * ∫ s in Set.Ioi (0 : ℝ),
         Real.exp (-(2 * s)) * ((∫ v in Set.Ioi s, Real.exp (s - v) * F v) / F s) ^ 2
     ∃ (Fpos Fneg : ℝ → ℝ) (s₁ s₂ ε γ : ℝ),
       0 < s₁ ∧ s₁ < s₂ ∧ 0 < ε ∧ 0 < γ ∧
       ContDiff ℝ (⊤ : ℕ∞) Fpos ∧ ContDiff ℝ (⊤ : ℕ∞) Fneg ∧
       StrictAntiOn Fpos (Set.Ici 0) ∧ StrictAntiOn Fneg (Set.Ici 0) ∧
       (∃ lo hi : ℝ, 0 < lo ∧ ∀ t : ℝ, 0 ≤ t →
         lo ≤ Fpos t ∧ Fpos t ≤ hi ∧ lo ≤ Fneg t ∧ Fneg t ≤ hi) ∧
       (∀ s : ℝ, s ∉ Set.Icc s₁ s₂ → Fpos s = Fneg s) ∧
       (∀ j : ℕ, 2 ≤ j → laplace Fpos (coalRate j) = laplace Fneg (coalRate j)) ∧
       (∀ i j : ℕ, 2 ≤ j → j ≤ i →
         (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s,
            Real.exp (-(coalRate i * s + coalRate j * (t - s))) * Fpos s * Fpos t) =
         (∫ s in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi s,
            Real.exp (-(coalRate i * s + coalRate j * (t - s))) * Fneg s * Fneg t)) ∧
       argSlope Fneg - argSlope Fpos ≥ 12 * ε * γ) ∧
    -- (6) Theorem 1.6 & Lemmas 7.1–7.2: Rational-tail Gershgorin bound, 6th-power Jackson kernel,
    --     upper-bound rate balancing, and disjoint C^s constant-tail bump separation
    ((∀ (amin aStar δ : ℝ) (r : ℂ),
        0 < amin → amin ≤ aStar → 0 ≤ δ → -(amin / 4) ≤ r.re →
        let M : Matrix (Fin 3) (Fin 3) ℂ :=
          r • (Matrix.diagonal (![0, 1, 2] : Fin 3 → ℝ)).map (algebraMap ℝ ℂ) +
          ((2 * δ : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (aStar : ℂ) • matB.map (algebraMap ℝ ℂ)
        amin ^ 3 / 4 ≤ ‖Matrix.det M‖) ∧
     (∃ c_lo C_hi : ℝ, 0 < c_lo ∧ 0 < C_hi ∧
        ∀ m : ℕ, 1 ≤ m →
          let K : ℝ → ℝ := fun θ => (Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 6
          c_lo * (m : ℝ) ^ 4 ≤ (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, K θ * Real.sin θ ∧
          (1 / 2) * ∫ θ in Set.Ioo (0 : ℝ) Real.pi, θ * K θ * Real.sin θ ≤ C_hi * (m : ℝ) ^ 3) ∧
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
              C_up * max ((M : ℝ) ^ (-(s : ℤ))) ((Real.log L / L) ^ s)) ∧
     (∀ (s : ℕ) (T amin a₀ amax H : ℝ),
        1 ≤ s → 0 < T → 0 < amin → amin < a₀ → a₀ < amax → a₀ < H →
        ∃ c_b : ℝ, 0 < c_b ∧
          ∀ q : ℕ, 1 ≤ q →
            ∃ ψ : Fin q → ℝ → ℝ,
              (∀ j : Fin q, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ ∀ t : ℝ, t ∉ Set.Ioo 0 T → ψ j t = 0) ∧
              (∀ j₁ j₂ : Fin q, ∀ t : ℝ, j₁ ≠ j₂ → ψ j₁ t = 0 ∨ ψ j₂ t = 0) ∧
              (∀ u : Fin q → ℝ, (∀ j : Fin q, |u j| ≤ 1) →
                let a_u : ℝ → ℝ := fun t => a₀ + ∑ j : Fin q, u j * ψ j t
                let a_neg : ℝ → ℝ := fun t => a₀ - ∑ j : Fin q, u j * ψ j t
                (∀ t : ℝ, T ≤ t → a_u t = a₀) ∧
                (∀ t : ℝ, 0 ≤ t → amin ≤ a_u t ∧ a_u t ≤ amax) ∧
                (∀ k ≤ s, ∀ t : ℝ, 0 ≤ t → |iteratedDeriv k a_u t| ≤ H) ∧
                ((∃ j : Fin q, |u j| = 1) →
                  ∃ t ∈ Set.Ioo 0 T, 2 * c_b * (q : ℝ) ^ (-(s : ℤ)) ≤ |a_u t - a_neg t|)))) := by
  sorry

end TwoLocusContrastsTarget
