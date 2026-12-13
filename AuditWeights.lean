import FourRows.Tower

open OAI.NumberTheory.Transcendence

#check FourRows.CRT.original_independent
#print axioms FourRows.CRT.original_independent
#print axioms FourRows.CRT.all_pass
#print axioms FourRows.CRT.unbounded
#print axioms FourRows.CRT.quarter_selected
#print axioms FourRows.CRT.twoFifths_selected
#print axioms FourRows.CRT.prime_selected
#print axioms FourRows.tower_iff

-- Check all indices, the actual Gamma evaluations and complex coefficient field.
example :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (Sum.elim
        (Sum.elim (fun n : ℕ => riemannZeta (2 * n + 3))
          (fun n : ℕ => ∑' r : ℕ, (-1 : ℂ) ^ r / (2 * r + 1) ^ (2 * n + 2)))
        (Sum.elim (fun p : Nat.Primes => (Real.log (p.val : ℝ) : ℂ))
          (fun i : Option FourRows.CRT.Offered =>
            i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (j.val.x : ℂ))))) ↔
    AlgebraicIndependent qbar (FourRows.numerical fun i : FourRows.CRT.Offered => i.val.x) :=
  Iff.rfl
