import FourRows.Seeds
import FourRows.Cyclotomic

namespace FourRows.CRT
open OAI.NumberTheory.Transcendence.Exponential Submodule

noncomputable def column (i : Point) (g : GammaGal) : ℚ := cycFrac g i.x - 1 / 2

theorem selected_independent : LinearIndependent ℚ (fun i : Index => column i.val) :=
  independent column gammaEval fun n hn i hi => gammaEval_centered n hn i.x (i.den_dvd.trans hi)

abbrev Offered := {i : Point // offered i}

/-- This equivalence records the exact proof obligation for the unscreened table. -/
theorem full_iff : LinearIndependent ℚ (fun i : Offered => column i.val) ↔
    ∀ j : Point, offered j → passes j := by
  constructor
  · intro h j hj habs
    let n := j.d.factorial
    let T := gammaLift n (Nat.factorial_pos _)
    let W := span ℚ ((fun i : Offered => column i.val) '' (Set.univ \ {⟨j, hj⟩}))
    have ht (i : Point) (hi : i.d ≤ j.d) : T (weight n i) = column i :=
      gammaLift_centered _ _ _ (i.den_dvd.trans (Nat.dvd_factorial (by linarith [i.den_ge]) hi))
    have hle : span ℚ (weight n '' {i | offered i ∧ i.code < j.code}) ≤ W.comap T := by
      apply span_le.mpr
      rintro _ ⟨i, ⟨hi, hlt⟩, rfl⟩
      change T (weight n i) ∈ W
      rw [ht i (by have := Point.before.mp hlt; omega)]
      apply subset_span
      refine ⟨⟨i, hi⟩, ⟨Set.mem_univ _, ?_⟩, rfl⟩
      intro he
      exact hlt.ne (congrArg (fun k : Offered => k.val.code) (Set.mem_singleton_iff.mp he))
    have hv : T (weight n j) ∈ W := hle habs
    rw [ht j le_rfl] at hv
    exact linearIndependent_iff_notMem_span.mp h ⟨j, hj⟩ hv
  · intro h
    let f : Offered → Index := fun i => ⟨i.val, i.property, h i.val i.property⟩
    exact selected_independent.comp f
      (fun _ _ he => Subtype.ext (congrArg (fun k : Index => k.val) he))

end FourRows.CRT
