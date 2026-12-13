import FourRows.Dirichlet
import FourRows.Gamma
import FourRows.Logs
import FourRows.Periods
import FourRows.Tower

/-! The tower uses two different intermediate fields. Only the Γ values
and π need to be algebraic over the intersection. -/

noncomputable section
namespace FourRows
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MumfordTate

variable {ι : Type}

/-- The arithmetic input for any proposed Γ family is exactly linear
independence of its centered cyclotomic columns. -/
theorem joint_iff (x : ι → ℚ) (hx : ∀ i, Int.fract (x i) ≠ 0) :
    AlgebraicIndependent qbar (numerical x) ↔
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) := by
  refine tower_iff (HGeometric.purePart id).periodField F1 primeLogs_pure
    primeLogs_F1 dirichlet_F1 x (piGamma x) ?_ ?_ rfl
    (piGamma_ai_iff_centered x (fun i => rat_noninteger_iff.mpr (hx i)))
  · rintro (_|i)
    · exact isAlgebraic_algebraMap (A := ℂ)
        (⟨_, pi_pure⟩ : (HGeometric.purePart id).periodField)
    · exact gamma_pure _ (hx i)
  · rintro (_|i)
    · exact isAlgebraic_algebraMap (A := ℂ) (⟨_, pi_F1⟩ : F1)
    · exact gamma_F1 _ (hx i)

/-- The other rows stay fixed. For every finite set of Gamma indices and
every positive common denominator, test one row per invertible residue. -/
theorem joint_iff_finite_matrices (x : ι → ℚ) (hx : ∀ i, Int.fract (x i) ≠ 0) :
    AlgebraicIndependent qbar (numerical x) ↔
    ∀ (s : Finset ι) (N : ℕ), 0 < N → (∀ i : ↥s, (x i).den ∣ N) →
      LinearIndependent ℚ (fun (i : ↥s) (u : (ZMod N)ˣ) =>
        Int.fract (((u : ZMod N).val : ℚ) * x i) - 1 / 2) := by
  rw [joint_iff x hx, linearIndependent_iff_finset_linearIndependent]
  constructor
  · intro h s N hN hd
    exact (centered_li_iff_zmod_weights (fun i : ↥s => x i) hN hd).mp (h s)
  · intro h s
    let N := ∏ i ∈ s, (x i).den
    have hN : 0 < N := Finset.prod_pos (fun i _ => (x i).den_pos)
    have hd : ∀ i : ↥s, (x i).den ∣ N := fun i =>
      Finset.dvd_prod_of_mem (fun j => (x j).den) i.property
    exact (centered_li_iff_zmod_weights (fun i : ↥s => x i) hN hd).mpr (h s N hN hd)

/-- The index is infinite and contains every 1/p for odd primes, 1/4 and 2/5. -/
theorem selected_joint : AlgebraicIndependent qbar (numerical CRT.arg) :=
  (joint_iff _ (fun i : CRT.Index => i.val.fract_ne)).mpr CRT.selected_independent

theorem original_iff :
    AlgebraicIndependent qbar (numerical fun i : CRT.Offered => i.val.x) ↔
    ∀ j : Point, CRT.offered j → CRT.passes j :=
  (joint_iff _ (fun i : CRT.Offered => i.val.fract_ne)).trans CRT.full_iff

end FourRows
end
