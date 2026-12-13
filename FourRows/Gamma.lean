module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpecial
public import OAI.NumberTheory.Transcendence.Proofs.ExponentialPi
public import OAI.NumberTheory.Transcendence.Proofs.ExponentialIndependence
public import FourRows.Cyclotomic

/-!
# Simultaneous Gamma values and π

The CM label of Γ(x) is g ↦ 1 - cycFrac g x. Removing its constant part
gives a criterion involving only linear independence of rational functions
on the units modulo a common denominator of each finite subfamily.
-/

@[expose] public section
noncomputable section

namespace FourRows

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.Exponential.EP

variable {ι : Type}

/-- The `none` coordinate is π. -/
def piGamma (x : ι → ℚ) : Option ι → ℂ :=
  fun j => j.elim (Real.pi : ℂ) (fun i => Complex.Gamma (x i))

/-- The grading detects independence in the CM subspace. The assembled label
map is injective there, so this is an exact equivalence. -/
theorem piGamma_ai_iff_labels (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n) :
    AlgebraicIndependent qbar (piGamma x) ↔
    LinearIndependent ℚ (fun i : Option ι =>
      i.elim (1 : GammaGal → ℚ) (fun j => gammaLabel (x j))) := by
  let : Grading := Grading.assembled
  have hm : ∀ i, mclass (piGamma x i) ∈ cmSpace := by
    intro i
    cases i with
    | none => exact pi_mem.2
    | some j => exact (GammaLabels.assembled.gamma _ (hx j)).1.2
  obtain ⟨L, hL⟩ := Labels.assembled.exists_label
  have h : L ∘ (mclass ∘ piGamma x) = fun i : Option ι =>
      i.elim (1 : GammaGal → ℚ) (fun j => gammaLabel (x j)) := by
    funext i
    cases i with
    | none =>
      change L (mclass (Real.pi : ℂ)) = 1
      exact tate_class ▸ hL.tate
    | some j => exact GammaLabels.assembled.label hL (hx j)
  have hspan : Submodule.span ℚ (Set.range (mclass ∘ piGamma x)) ≤ cmSpace := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hm i
  rw [free_cm.ai_iff hm, ← h]
  exact (L.linearIndependent_iff_of_injOn ((Labels.assembled.injective hL).mono hspan)).symm

theorem piGamma_ai_of_labels (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n)
    (hw : LinearIndependent ℚ (fun i : Option ι =>
      i.elim (1 : GammaGal → ℚ) (fun j => gammaLabel (x j)))) :
    AlgebraicIndependent qbar (piGamma x) :=
  (piGamma_ai_iff_labels x hx).mpr hw

theorem piGamma_ai_iff_centered (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n) :
    AlgebraicIndependent qbar (piGamma x) ↔
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) :=
  (piGamma_ai_iff_labels x hx).trans (piGamma_labels_li_iff_centered x hx)

theorem piGamma_ai_of_centered (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n)
    (hw : LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2)) :
    AlgebraicIndependent qbar (piGamma x) :=
  (piGamma_ai_iff_centered x hx).mpr hw

/-- For a fixed common denominator the rows are the units modulo N. -/
theorem piGamma_ai_iff_zmod_weights (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n)
    {N : ℕ} (hN : 0 < N) (hd : ∀ i, (x i).den ∣ N) :
    AlgebraicIndependent qbar (piGamma x) ↔
    LinearIndependent ℚ (fun (i : ι) (u : (ZMod N)ˣ) =>
      Int.fract (((u : ZMod N).val : ℚ) * x i) - 1 / 2) :=
  (piGamma_ai_iff_centered x hx).trans (centered_li_iff_zmod_weights x hN hd)

/-- Necessity and sufficiency of the rational weight test on finite subfamilies. -/
theorem piGamma_ai_iff_finite_weights (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n) :
    AlgebraicIndependent qbar (piGamma x) ↔
    ∀ s : Finset ι, ∃ N : ℕ, 0 < N ∧ (∀ i : ↥s, (x i).den ∣ N) ∧
      LinearIndependent ℚ (fun (i : ↥s) (u : {u : ℕ // Nat.Coprime u N}) =>
        Int.fract ((u.val : ℚ) * x i) - 1 / 2) :=
  (piGamma_ai_iff_centered x hx).trans (centered_li_iff_finite_weights x)

/-- A rational weight test for simultaneous algebraic independence with π. -/
theorem piGamma_ai (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n)
    (hw : ∀ s : Finset ι, ∃ N : ℕ, 0 < N ∧ (∀ i : ↥s, (x i).den ∣ N) ∧
      LinearIndependent ℚ (fun (i : ↥s) (u : {u : ℕ // Nat.Coprime u N}) =>
        Int.fract ((u.val : ℚ) * x i) - 1 / 2)) :
    AlgebraicIndependent qbar (piGamma x) :=
  (piGamma_ai_iff_finite_weights x hx).mpr hw

end FourRows
