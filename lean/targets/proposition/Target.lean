import Mathlib

open scoped MatrixOrder ComplexOrder

noncomputable def pureProjector {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ψ i * star (ψ j)

noncomputable def purifiedDensity {d r e : ℕ}
    (A : Matrix (Fin d) (Fin r × Fin e) ℂ) : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ :=
  fun i j => ∑ k : Fin e, A i.1 (i.2,k)*star (A j.1 (j.2,k))

/-- A rank-one marginal on a pair of parties forces any finite extension to
    factor as that pure projector times a normalized state of the other parties. -/
def wishpool_target_prop : Prop :=
  ∀ (d r e : ℕ), 0 < d → 0 < r → 0 < e →
    ∀ (ψ : Fin d → ℂ) (A : Matrix (Fin d) (Fin r × Fin e) ℂ),
      (∑ i, star (ψ i) * ψ i)=1 → A*A.conjTranspose=pureProjector ψ →
      ∃ τ : Matrix (Fin r) (Fin r) ℂ, τ.PosSemidef ∧ Matrix.trace τ=1 ∧
        ∀ i j, purifiedDensity A i j=pureProjector ψ i.1 j.1 * τ i.2 j.2
