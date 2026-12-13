import FourRows.PiGamma
import FourRows.Joint

/-!
# A simultaneous algebraic independence theorem

The argument of Γ ranges over the original CRT table, without a rank
condition. The left summands use zero-based indices: ζ(3), ζ(5), ... and
β(2), β(4), ... . On the right, every prime appears once and the last
`none` coordinate is π.
-/

namespace FourRows

/-- No finite nonzero polynomial over the complex algebraic numbers
vanishes on this family. -/
theorem joint_independence :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        (Sum.elim (fun n : ℕ => riemannZeta (2 * n + 3))
          (fun n : ℕ => ∑' r : ℕ, (-1 : ℂ) ^ r / (2 * r + 1) ^ (2 * n + 2)))
        (Sum.elim (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ))
          (fun i : Option CRT.Offered =>
            i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (j.val.x : ℂ))))) :=
  original_iff.mpr CRT.all_pass

/-- Every polynomial has finite support, with no bound on the number of
variables or total degree. Mixed monomials involving all rows are allowed. -/
theorem no_polynomial_relation
    (P : MvPolynomial ((ℕ ⊕ ℕ) ⊕ Nat.Primes ⊕ Option CRT.Offered)
      (algebraicClosure ℚ ℂ)) (hP : P ≠ 0) :
    MvPolynomial.aeval (numerical fun i : CRT.Offered => i.val.x) P ≠ 0 :=
  fun h => hP (joint_independence.eq_zero_of_aeval_eq_zero P h)

end FourRows
