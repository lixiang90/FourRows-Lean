import PeriodJoin302
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.MixedTate.OverOne
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.EulerPi
import OAI.NumberTheory.Transcendence.Exponential.Numerical.Independence
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! Joint specialization of the full Dirichlet theorem. -/

noncomputable section
namespace FourRows

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate

theorem dirichlet_F1 : AlgebraicIndependent F1 DLIndex.val :=
  DirichletOver.all DirichletOverOne.assembled

theorem primeLogs_F1 (p : Nat.Primes) : primeLog p ∈ F1 := by
  let : OneKummerTheory := OneKummerTheory.assembled
  exact logField_le_F1 (mem_logField (primeLog_mem_logSpace p))

theorem zeta_beta_F1 : AlgebraicIndependent F1 PeriodJoin302.values :=
  PeriodJoin302.specialize F1 dirichlet_F1

theorem jointBase :
    AlgebraicIndependent qbar (Sum.elim PeriodJoin302.values
      (fun i : Option Nat.Primes => i.elim (Real.pi : ℂ) primeLog)) := by
  let : OneKummerTheory := OneKummerTheory.assembled
  apply PeriodJoin302.joint dirichlet_F1
  · exact Exponential.PiAndPrimeLogs.assembled
  · rintro (_|p)
    · exact isAlgebraic_algebraMap (A := ℂ)
        (⟨_, logField_le_F1 Exponential.pi_mem_logField⟩ : F1)
    · exact isAlgebraic_algebraMap (A := ℂ) (⟨_, primeLogs_F1 p⟩ : F1)

end FourRows
end
