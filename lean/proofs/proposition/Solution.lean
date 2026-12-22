import Target
import Mathlib

open scoped BigOperators Matrix MatrixOrder ComplexOrder

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro d r e _ _ _ ψ A ψnorm gram
  let P := pureProjector ψ
  have projectorSquared : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, pureProjector]
    calc
      _ = ψ i * (∑ k, star (ψ k) * ψ k) * star (ψ j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = ψ i * star (ψ j) := by rw [ψnorm, mul_one]
  have orthogonalPart : (1 - P) * A = 0 := by
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero A (1 - P)).mp
    change (1 - P) * (A * A.conjTranspose) = 0
    rw [gram]
    change (1 - P) * P = 0
    rw [sub_mul, Matrix.one_mul, projectorSquared, sub_self]
  have projected : P * A = A := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at orthogonalPart
    exact orthogonalPart.symm
  let ξ : Fin r × Fin e → ℂ := fun k => ∑ i, star (ψ i) * A i k
  have factor (i : Fin d) (k : Fin r × Fin e) : A i k = ψ i * ξ k := by
    calc
      A i k = (P * A) i k := (congrArg (fun M : Matrix _ _ ℂ => M i k) projected).symm
      _ = ψ i * ξ k := by
        simp only [P, ξ, Matrix.mul_apply, pureProjector, Finset.mul_sum, mul_assoc]
  have gramTrace : Matrix.trace (A * A.conjTranspose) = 1 := by
    rw [gram]
    simpa only [Matrix.trace, Matrix.diag, pureProjector, mul_comm] using ψnorm
  have ξnorm : (∑ k, ξ k * star (ξ k)) = 1 := by
    calc
      (∑ k, ξ k * star (ξ k)) = Matrix.trace (A * A.conjTranspose) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, factor,
          star_mul]
        calc
          _ = (∑ i, star (ψ i) * ψ i) * (∑ k, ξ k * star (ξ k)) := by rw [ψnorm, one_mul]
          _ = _ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = 1 := gramTrace
  let C : Matrix (Fin r) (Fin e) ℂ := fun u v => ξ (u, v)
  refine ⟨C * C.conjTranspose, Matrix.posSemidef_self_mul_conjTranspose C, ?_, ?_⟩
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    change (∑ u : Fin r, ∑ v : Fin e, ξ (u, v) * star (ξ (u, v))) = 1
    simpa only [Fintype.sum_prod_type] using ξnorm
  · intro i j
    simp only [purifiedDensity, pureProjector, factor, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_mul]
    change (∑ k : Fin e, ψ i.1 * ξ (i.2, k) * (star (ξ (j.2, k)) * star (ψ j.1))) =
      ψ i.1 * star (ψ j.1) * (∑ k : Fin e, ξ (i.2, k) * star (ξ (j.2, k)))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
