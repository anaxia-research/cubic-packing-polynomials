import Mathlib

/-!
# Section 3: the symmetry behind Gjaldbæk's theorem

For `P(x,y) = A/2 x² + B x y + C/2 y² + D x + E y + F`, if `ρ` is `H`-orthogonal to the
gradient of `P` at `q`, then `P (q + ρ) = P (q - ρ)`.  On the line through the centre `z₀`
in direction `u`, the vector `ρ = J H u` has this property, and `ρᵀ H ρ = det H · uᵀ H u`.
-/

namespace SectorPacking

/-- The quadratic polynomial with Hessian `[[A, B], [B, C]]`, linear part `(D, E)`,
constant `F`. -/
noncomputable def P (A B C D E F x y : ℝ) : ℝ :=
  A / 2 * x ^ 2 + B * x * y + C / 2 * y ^ 2 + D * x + E * y + F

/-- Values at `q ± ρ` agree when `ρ` is orthogonal to the gradient at `q`. -/
theorem P_symm (A B C D E F q₁ q₂ ρ₁ ρ₂ : ℝ)
    (h : ρ₁ * (A * q₁ + B * q₂ + D) + ρ₂ * (B * q₁ + C * q₂ + E) = 0) :
    P A B C D E F (q₁ + ρ₁) (q₂ + ρ₂) = P A B C D E F (q₁ - ρ₁) (q₂ - ρ₂) := by
  unfold P
  linear_combination 2 * h

/-- The direction `ρ = J H u` is `H`-orthogonal to `u`. -/
theorem conj_orth (A B C u₁ u₂ : ℝ) :
    (-(B * u₁ + C * u₂)) * (A * u₁ + B * u₂) + (A * u₁ + B * u₂) * (B * u₁ + C * u₂) = 0 := by
  ring

/-- `ρᵀ H ρ = det H · uᵀ H u` for `ρ = J H u`. -/
theorem conj_norm (A B C u₁ u₂ : ℝ) :
    let ρ₁ := -(B * u₁ + C * u₂)
    let ρ₂ := A * u₁ + B * u₂
    A * ρ₁ ^ 2 + 2 * B * ρ₁ * ρ₂ + C * ρ₂ ^ 2
      = (A * C - B ^ 2) * (A * u₁ ^ 2 + 2 * B * u₁ * u₂ + C * u₂ ^ 2) := by
  intro ρ₁ ρ₂
  simp only [ρ₁, ρ₂]
  ring

/-- Gjaldbæk's symmetry on the line through the centre: if `z₀` is the centre
(`H z₀ + g = 0`), then for every `s` the points `z₀ + s u ± J H u` have equal values. -/
theorem centre_line_symm (A B C D E F z₁ z₂ u₁ u₂ s : ℝ)
    (hc₁ : A * z₁ + B * z₂ + D = 0) (hc₂ : B * z₁ + C * z₂ + E = 0) :
    P A B C D E F (z₁ + s * u₁ + -(B * u₁ + C * u₂)) (z₂ + s * u₂ + (A * u₁ + B * u₂))
      = P A B C D E F (z₁ + s * u₁ - -(B * u₁ + C * u₂)) (z₂ + s * u₂ - (A * u₁ + B * u₂)) := by
  apply P_symm
  have e1 : A * (z₁ + s * u₁) + B * (z₂ + s * u₂) + D = s * (A * u₁ + B * u₂) := by
    linear_combination hc₁
  have e2 : B * (z₁ + s * u₁) + C * (z₂ + s * u₂) + E = s * (B * u₁ + C * u₂) := by
    linear_combination hc₂
  rw [e1, e2]
  ring

/-- Section 5, the row form: if the quadratic part is `λ/2 (u x + v y)²`, `u e₁ + v e₂ = 1`
and `w = (-v, u)`, then `P (k e + t w)` is `λ/2 k²` plus an affine function of `(k, t)`
whose `t`-coefficient is `b = -D v + E u`. -/
theorem row_form (lam u v D E F e₁ e₂ k t : ℝ) (he : u * e₁ + v * e₂ = 1) :
    P (lam * u ^ 2) (lam * u * v) (lam * v ^ 2) D E F (k * e₁ + t * (-v)) (k * e₂ + t * u)
      = lam / 2 * k ^ 2 + (D * e₁ + E * e₂) * k + (-D * v + E * u) * t + F := by
  unfold P
  have : u * (k * e₁ + t * (-v)) + v * (k * e₂ + t * u) = k := by
    linear_combination k * he
  linear_combination (lam / 2) * (u * (k * e₁ + t * (-v)) + v * (k * e₂ + t * u) + k) * this

end SectorPacking
