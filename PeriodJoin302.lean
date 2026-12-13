import OAI.NumberTheory.Transcendence.MixedTate.Dirichlet.TrivialIndex
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
The upstream source is openai/math at 0a7d702b, modules Index and TrivialIndex.
Only those two modules are imported from that library. The general
Dirichlet independence theorem is an explicit hypothesis, not an axiom.
The two other hypotheses in joint specify the base family independently.
-/

noncomputable section
namespace PeriodJoin302

open OAI.NumberTheory.Transcendence.MixedTate

/-- The index m = 0 gives Catalan's constant, m = 1 gives beta(4), etc. -/
def betaIndex (m : ℕ) : DLIndex where
  n := 2*m+2
  N := 4
  χ := DLIndex.four
  two_le := by omega
  positive := by decide
  prim := DLIndex.four_isPrimitive
  parity := by
    rw [DLIndex.four_neg_one, show 2*m+2-1 = 2*m+1 by omega, pow_succ, pow_mul]
    simp

def beta (m : ℕ) : ℂ :=
  ∑' r : ℕ, (-1 : ℂ)^r / (2*r+1)^(2*m+2)

theorem beta_eq (m : ℕ) : beta m = (betaIndex m).val := by
  have hv : HasSum (fun n : ℕ => ((ZMod.χ₄ n : ℤ) : ℂ) / (n:ℂ)^(2*m+2))
      (betaIndex m).val := (betaIndex m).hasSum
  have hi : Function.Injective (fun r : ℕ => 2*r+1) := by
    intro a b h
    dsimp at h
    omega
  have hz : ∀ n : ℕ, n ∉ Set.range (fun r : ℕ => 2*r+1) →
      ((ZMod.χ₄ n : ℤ) : ℂ) / (n:ℂ)^(2*m+2) = 0 := by
    intro n hn
    have hne : 2*(n/2)+1 ≠ n := fun e => hn ⟨_, e⟩
    rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos (show n%2 = 0 by omega), Int.cast_zero, zero_div]
  have ho := (hi.hasSum_iff
    (f := fun n : ℕ => ((ZMod.χ₄ n : ℤ) : ℂ) / (n:ℂ)^(2*m+2)) hz).mpr hv
  unfold beta
  refine Eq.trans ?_ ho.tsum_eq
  apply tsum_congr
  intro r
  rw [Function.comp_apply, ZMod.χ₄_eq_neg_one_pow (by omega),
      show (2*r+1)/2 = r by omega]
  push_cast
  rfl

def indices : ℕ ⊕ ℕ → DLIndex := Sum.elim DLIndex.zeta betaIndex

theorem indices_injective : Function.Injective indices := by
  rintro (i|i) (j|j) e <;> have h := congrArg DLIndex.n e <;>
    simp only [indices, Sum.elim_inl, Sum.elim_inr, DLIndex.zeta, betaIndex] at h <;>
    first | omega | exact congrArg Sum.inl (by omega) | exact congrArg Sum.inr (by omega)

def values : ℕ ⊕ ℕ → ℂ :=
  Sum.elim (fun j : ℕ => riemannZeta (2*j+3)) beta

theorem specialize (F : Type) [Field F] [Algebra F ℂ]
    (h : AlgebraicIndependent F DLIndex.val) : AlgebraicIndependent F values := by
  have eq : values = DLIndex.val ∘ indices := by
    funext s
    cases s with
    | inl j => exact (DLIndex.zeta_val j).symm
    | inr m => exact beta_eq m
  rw [eq]
  exact h.comp indices indices_injective

/-- Extend scalars algebraically, then combine with an independent family
such as pi, prime logarithms and a suitable list of Gamma values. -/
theorem joint {ι : Type} {R F : Type} [Field R] [Field F]
    [Algebra R ℂ] [Algebra R F] [Algebra F ℂ] [IsScalarTower R F ℂ]
    (h : AlgebraicIndependent F DLIndex.val)
    {x : ι → ℂ} (hx : AlgebraicIndependent R x)
    (ha : ∀ i, IsAlgebraic F (x i)) :
    AlgebraicIndependent R (Sum.elim values x) := by
  have hy : AlgebraicIndependent ((algebraicClosure F ℂ).restrictScalars R) values :=
    (specialize F h).algebraicClosure
  refine hx.sumElim_of_tower ?_ hy
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨x i, mem_algebraicClosure_iff.mpr (ha i)⟩, rfl⟩

/-- For the second projection of DirichletOver, take F to contain both
the 1-motive field and all ordinary multiple zeta values. -/
theorem betaOverAlgebraic (F : Type) [Field F] [Algebra F ℂ]
    (h : AlgebraicIndependent F (fun i : DLIndex.Nontriv => i.1.val)) :
    AlgebraicIndependent (algebraicClosure F ℂ) beta := by
  let f : ℕ → DLIndex.Nontriv := fun m => ⟨betaIndex m, DLIndex.four_ne_one⟩
  have hf : Function.Injective f := by
    intro m n e
    have he := congrArg (fun i : DLIndex.Nontriv => i.1.n) e
    change 2*m+2 = 2*n+2 at he
    omega
  have eq : beta = (fun i : DLIndex.Nontriv => i.1.val) ∘ f :=
    funext beta_eq
  rw [eq]
  exact (h.comp f hf).algebraicClosure

#print axioms PeriodJoin302.joint
#print axioms PeriodJoin302.betaOverAlgebraic

end PeriodJoin302
end
