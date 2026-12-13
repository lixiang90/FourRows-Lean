import PeriodJoin302
import FourRows.Full
import OAI.NumberTheory.Transcendence.Shared.PrimeLogs

/-! The two intermediate fields need not be contained in one another. -/

noncomputable section
namespace FourRows

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.MixedTate

variable {ι : Type}

def numerical (x : ι → ℚ) : (ℕ ⊕ ℕ) ⊕ Nat.Primes ⊕ Option ι → ℂ :=
  Sum.elim PeriodJoin302.values (Sum.elim primeLog
    (fun i : Option ι => i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (x j))))

theorem tower_iff (P F : IntermediateField qbar ℂ)
    (hl : AlgebraicIndependent P primeLog)
    (hf : ∀ p, primeLog p ∈ F)
    (hL : AlgebraicIndependent F DLIndex.val)
    (x : ι → ℚ) (b : Option ι → ℂ)
    (hp : ∀ i, IsAlgebraic P (b i))
    (hb : ∀ i, IsAlgebraic F (b i))
    (he : b = fun i : Option ι => i.elim (Real.pi : ℂ) (fun j => Complex.Gamma (x j)))
    (hc : AlgebraicIndependent qbar b ↔
      LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2)) :
    AlgebraicIndependent qbar (numerical x) ↔
      LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) := by
  rw [← hc, numerical, ← he]
  constructor
  · intro h
    let f : Option ι → (ℕ ⊕ ℕ) ⊕ Nat.Primes ⊕ Option ι := fun i => .inr (.inr i)
    exact h.comp f (by intro a b h'; exact Sum.inr.inj (Sum.inr.inj h'))
  intro hg
  have hl' : AlgebraicIndependent ((algebraicClosure P ℂ).restrictScalars qbar) primeLog :=
    hl.algebraicClosure
  have hbase : AlgebraicIndependent qbar (Sum.elim primeLog b) := by
    refine hg.sumElim_of_tower ?_ hl'
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, mem_algebraicClosure_iff.mpr (hp i)⟩, rfl⟩
  apply PeriodJoin302.joint hL hbase
  rintro (p|i)
  · exact isAlgebraic_algebraMap (A := ℂ) (⟨_, hf p⟩ : F)
  · exact hb i

end FourRows
end
