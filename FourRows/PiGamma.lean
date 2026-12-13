import FourRows.Full
import FourRows.Gamma

namespace FourRows

/-- An independent checkpoint. This uses neither the Dirichlet theorem nor
the field comparison for logarithms. The table has no rank filter. -/
theorem piGamma_original :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i : Option CRT.Offered =>
        i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (j.val.x : ℂ))) :=
  (piGamma_ai_iff_centered (fun j : CRT.Offered => j.val.x)
    (fun j => OAI.NumberTheory.Transcendence.Exponential.rat_noninteger_iff.mpr
      j.val.fract_ne)).mpr CRT.original_independent

end FourRows
