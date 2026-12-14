-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

@[expose] public section

namespace TwoLocusContrasts

open scoped BigOperators Matrix

/-! ### Four-Carrier Markov Generator and Triangular Difference Transform (§2) -/

/-- Coalescence generator matrix `C` on `{0, 1, 2}` shared carriers. -/
def matC : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-6, 4, 0;
      0, -3, 1;
      0, 0, -1]

/-- Recombination generator matrix `K` on `{0, 1, 2}` shared carriers. -/
def matK : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 0;
     1, -1, 0;
     0, 2, -2]

/-- Lower-triangular difference matrix `S`. -/
def matS : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     -1, 1, 0;
     1, -2, 1]

/-- Inverse `S⁻¹` of the triangular difference matrix. -/
def matSInv : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     1, 1, 0;
     1, 2, 1]

/-- Transformed coalescence matrix `B = S C S⁻¹` with nonnegative off-diagonal entries. -/
def matB : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-2, 4, 0;
      0, -5, 1;
      1, 4, -3]

/-- Diagonal propagation-speed matrix `D = diag(0, 1, 2)`. -/
def matD : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0, 1, 2]

/-- Positive survival eigenvector `q = (4, 1, 4)ᵀ` satisfying `B q = -q`. -/
def vecQ : Fin 3 → ℝ := ![4, 1, 4]

/-- State-2 unit basis vector `e₂ = (0, 0, 1)ᵀ`. -/
def vecE2 : Fin 3 → ℝ := ![0, 0, 1]

/-- All-ones vector `1 = (1, 1, 1)ᵀ`. -/
def vecOne : Fin 3 → ℝ := ![1, 1, 1]

/-- Propagation speeds `(0, 1, 2)` associated with the three transformed coordinates. -/
def speedVal : Fin 3 → ℝ := ![0, 1, 2]

/-- Diagonal decay multipliers `(2, 5, 3)` of `-B`. -/
def diagB : Fin 3 → ℝ := ![2, 5, 3]

/-- Survival exponential factor `E_b(t, u) = exp(-∫_t^{t+u} (b a(v) + 2 δ(v)) dv)`. -/
noncomputable def expFactor (a δ : ℝ → ℝ) (b t u : ℝ) : ℝ :=
  Real.exp (-(∫ v in t..(t + u), (b * a v + 2 * δ v)))

/-! ### Admissible Rates, Residual Mean, and Causal Transport Predicates (§§2–3) -/

/-- A function is uniformly bounded above and strictly away from zero on `[0, ∞)`. -/
def IsBoundedPos (f : ℝ → ℝ) (fmin fmax : ℝ) : Prop :=
  0 < fmin ∧ fmin ≤ fmax ∧ ∀ t : ℝ, 0 ≤ t → fmin ≤ f t ∧ f t ≤ fmax

/-- Residual mean ODE `m'(t) = (a(t) + δ(t)) m(t) - κ(t)` on `[0, ∞)`. -/
def SatisfiesMeanODE (a κ δ m : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt m ((a t + δ t) * m t - κ t) t

/-- Inward-characteristic integral transport system Eq. (2.6) on `[0, ∞)²`. -/
def SatisfiesInwardTransport (a δ : ℝ → ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  ∀ (i : Fin 3) (t x : ℝ), 0 ≤ t → 0 ≤ x →
    w i t x = w i 0 (x + speedVal i * t) +
      ∫ s in (0 : ℝ)..t,
        (2 * δ s * w i s (x + speedVal i * (t - s)) -
          a s * (∑ j : Fin 3, matB i j * w j s (x + speedVal i * (t - s))))

/-- Exact boundary traces Eq. (2.5): `w₀(t,0) = 0`, `w₁(t,0) = 0`, `2 w₂(t,0) = a(t) m(t)²`. -/
def SatisfiesBoundaryTrace (a m : ℝ → ℝ) (w : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → w 0 t 0 = 0 ∧ w 1 t 0 = 0 ∧ 2 * w 2 t 0 = a t * (m t) ^ 2

/-- Gauge-transformed (`δ`-free) inward-characteristic transport system Eq. (3.3). -/
def SatisfiesGaugeTransport (a : ℝ → ℝ) (U : Fin 3 → ℝ → ℝ → ℝ) : Prop :=
  ∀ (i : Fin 3) (t x : ℝ), 0 ≤ t → 0 ≤ x →
    U i t x = U i 0 (x + speedVal i * t) -
      ∫ s in (0 : ℝ)..t,
        a s * (∑ j : Fin 3, matB i j * U j s (x + speedVal i * (t - s)))

/-- Laplace transform on `(0, ∞)` evaluated at real rate `z`. -/
noncomputable def laplaceReal (g : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(z * x)) * g x

/-! ### Original Pairwise SMC and Conserved-Orbit Lotka-Volterra System (§5) -/

/-- Conserved energy `ℰ(X, v) = ln X + 1/X + ln v + 1/v` on the positive quadrant. -/
noncomputable def smcEnergy (X v : ℝ) : ℝ :=
  Real.log X + 1 / X + Real.log v + 1 / v

/-- Conserved logarithmic energy `ℰ̃(x, y) = x + e^{-x} + y + e^{-y}` on `ℝ²`. -/
noncomputable def smcLogEnergy (x y : ℝ) : ℝ :=
  x + Real.exp (-x) + y + Real.exp (-y)

/-- Known-clock 2D SMC initial-value ODE system Eq. (5.2). -/
def SatisfiesSMCKnownODE (κ δ : ℝ) (f_smc P q : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s →
    HasDerivAt P (-(κ * Real.exp (-(δ * s))) / q s) s ∧
    HasDerivAt q (f_smc s / (P s) ^ 2) s

/-- Planar conserved-orbit Lotka-Volterra ODE Eq. (5.3). -/
def SatisfiesLVSystem (X v : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt X (X t * (1 - v t)) t ∧
    HasDerivAt v ((v t) ^ 2 * (1 - 1 / X t)) t

/-! ### Single-Locus Coalescent Rates and Bilinear Moment Functionals (§6) -/

/-- Pairwise coalescent rate `b_k = k(k - 1)/2` for `k` extant lineages. -/
noncomputable def coalRate (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) - 1) / 2

/-- Distinct union `𝒵 = {b_j, b_j + 2 : j ≥ 2}` of single-locus moment frequencies. -/
def Zset : Set ℝ :=
  {z : ℝ | ∃ j : ℕ, 2 ≤ j ∧ (z = coalRate j ∨ z = coalRate j + 2)}

/-- Coalescent-time residual mean functional `U_F(s) = ∫_s^∞ e^{s - v} F(v) dv`. -/
noncomputable def coalU (F : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ v in Set.Ioi s, Real.exp (s - v) * F v

/-- Ordered single-locus bilinear second-moment integral `I_{i,j}[F]` of Eq. (6.1). -/
noncomputable def singleLocusBilinear (i j : ℕ) (F : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ),
    ∫ t in Set.Ioi s, Real.exp (-(coalRate i * s + coalRate j * (t - s))) * F s * F t

/-- Leading `r⁻²` exact-ARG delay-slope functional `J(F) = 2 ∫_0^∞ e^{-2s} (U_F(s)/F(s))² ds`. -/
noncomputable def argDelaySlopeFunc (F : ℝ → ℝ) : ℝ :=
  2 * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(2 * s)) * (coalU F s / F s) ^ 2

/-! ### Rational Tail Matrix, Shifted Chebyshev Polynomials, and Minimax Rate (§7) -/

/-- Complex rational-tail resolvent matrix `r D + 2 δ I - a_* B`. -/
noncomputable def tailMatrixC (aStar δ : ℝ) (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  r • matD.map (algebraMap ℝ ℂ) +
    ((2 * δ : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
    (aStar : ℂ) • matB.map (algebraMap ℝ ℂ)

/-- Diagonally scaled rational-tail matrix `r D + 2 δ I - a_* diag(q)⁻¹ B diag(q)`. -/
noncomputable def tailMatrixScaledC (aStar δ : ℝ) (r : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun i => ((vecQ i : ℝ) : ℂ)⁻¹) *
    tailMatrixC aStar δ r *
    Matrix.diagonal (fun i => ((vecQ i : ℝ) : ℂ))

/-- Shifted Chebyshev polynomials `T_r*(y) = T_r(2y - 1)` on `[0, 1]`. -/
noncomputable def shiftedCheb : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => 2 * Polynomial.X - 1
  | n + 2 => (4 * Polynomial.X - 2) * shiftedCheb (n + 1) - shiftedCheb n

/-- Sum of absolute monomial coefficients `‖P‖_{ℓ¹}` of a real polynomial. -/
noncomputable def polyL1Norm (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ P.support, |P.coeff k|

/-- Unnormalized 6th-power Jackson trigonometric kernel `(sin(m θ / 2) / sin(θ / 2))⁶`. -/
noncomputable def jacksonKernelRaw (m : ℕ) (θ : ℝ) : ℝ :=
  (Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 6

/-- Matching deterministic minimax rate `max(M^{-s}, (log L / L)^s)` with `L = log(1/ε)`. -/
noncomputable def minimaxRate (s M : ℕ) (ε : ℝ) : ℝ :=
  max ((M : ℝ) ^ (-(s : ℤ)))
    ((Real.log (Real.log (1 / ε)) / Real.log (1 / ε)) ^ s)

end TwoLocusContrasts
