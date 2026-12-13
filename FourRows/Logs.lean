module

public import OAI.NumberTheory.Transcendence.Shared.PrimeLogs
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Groups.RSys.Grade
import OAI.NumberTheory.Transcendence.Groups.RSys.Goursat
import OAI.NumberTheory.Transcendence.Groups.RSys.Intersection
import OAI.NumberTheory.Transcendence.MumfordTate.K.Structure
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Frames
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Graded
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Independence
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! Prime logarithms over the field of pure geometric periods.

The marked multiplicative group works for any finite set of primes.
Its relative cohomology has a Tate graded part. The intersection theorem
then upgrades independence over the algebraic numbers to independence
over the entire pure period field.
-/

namespace FourRows

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.MumfordTate.Example

private theorem marksData (s : Set Nat.Primes) :
    (∃ marks : s → ℚˣ, ∀ p : s, Complex.exp (primeLog p.val) =
       (algebraMap ℚ ℂ) (marks p)) ∧
    LinearIndependent ℚ (fun i : Option s => i.elim tatePeriod (fun p => primeLog p.val)) := by
  classical
  let f : s → Nat.Primes := Subtype.val
  let marks : s → ℚˣ := fun p =>
    Units.mk0 ((f p).val : ℚ) (by exact_mod_cast (f p).prop.ne_zero)
  constructor
  · refine ⟨marks, ?_⟩
    intro p
    change Complex.exp (primeLog (f p)) = (algebraMap ℚ ℂ) (marks p)
    rw [exp_primeLog]
    simp [marks]
  have e : (fun i : Option s => i.elim tatePeriod (fun p => primeLog (f p))) =
      (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) ∘ Option.map f := by
    funext i
    cases i <;> rfl
  change LinearIndependent ℚ (fun i : Option s => i.elim tatePeriod (fun p => primeLog (f p)))
  rw [e]
  exact linearIndependent_tatePeriod_primeLog.comp (Option.map f)
    (Option.map_injective Subtype.val_injective)

private theorem independent_marks {ι : Type} [DecidableEq ι] [Fintype ι]
    (logs : ι → ℂ) (marks : ι → ℚˣ)
    (he : ∀ p, Complex.exp (logs p) = (algebraMap ℚ ℂ) (marks p))
    (hl : LinearIndependent ℚ (row logs)) :
    AlgebraicIndependent (HGeometric.purePart id).periodField logs := by
  let : DlogTheory := DlogTheory.assembled
  let : K.GeometricTheory :=
    @K.GeometricTheory.assemblyStep ArchTheorem.assembled StructureTheory.assembled
  let : RSys.GradeTheory.{0} :=
    @RSys.GradeTheory.assemblyStep.{0} StructureTheory.assembled
  let : RSys.IntersectionTheory.{0} :=
    @RSys.IntersectionTheory.assemblyStep.{0}
      (@RSys.Goursat.assemblyStep.{0} Chevalley.assembled)
  let L : Choice (algebraMap ℚ ℂ) marks := ⟨logs, he⟩
  have hg := K.GeometricTheory.category
  obtain ⟨r, _, hr⟩ := L.exists_frames
  change r.hsys.dual = system logs at hr
  have geom : HGeometric (system logs) := by
    rw [← hr]
    exact hg.dual (r.hsys_geometric .rat)
  have hai := independent logs hl (hg.comparison geom)
  exact (field_result_of_category logs hg geom hai).independent_pure

/-- All real prime logarithms, as complex numbers, are algebraically
independent over the period field of the pure part of HGeometric. -/
public theorem primeLogs_pure :
    AlgebraicIndependent (HGeometric.purePart id).periodField primeLog := by
  classical
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  let := hs.fintype
  obtain ⟨⟨marks, he⟩, hl⟩ := marksData s
  exact independent_marks _ marks he hl

end FourRows
