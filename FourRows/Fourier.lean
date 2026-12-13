module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! The primitive odd Fourier component on the unit group.
Orthogonality reconstructs the input function. Oddness kills the even
coefficients. Every imprimitive character factors through at least one
of the levels obtained by deleting a single prime factor.
-/

namespace FourRows

open DirichletCharacter

variable {d : ℕ} [NeZero d]

private noncomputable def coeff (f : (ZMod d)ˣ → ℂ) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ u, f u * χ ((u⁻¹ : (ZMod d)ˣ) : ZMod d)

private theorem reconstruction (f : (ZMod d)ˣ → ℂ) :
    ∑ χ : DirichletCharacter ℂ d, coeff f χ • (fun u : (ZMod d)ˣ => χ u) =
      (d.totient : ℂ) • f := by
  classical
  have orth (u x : (ZMod d)ˣ) :
      ∑ χ : DirichletCharacter ℂ d, χ ((u⁻¹ : (ZMod d)ˣ) : ZMod d) * χ x =
        if u = x then (d.totient : ℂ) else 0 := by
    simpa only [ZMod.inv_coe_unit, Units.val_inj] using
      sum_char_inv_mul_char_eq ℂ u.isUnit (x : ZMod d)
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coeff, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  simp [mul_ite, mul_comm]

private theorem coeff_even (f : (ZMod d)ˣ → ℂ) (ho : ∀ u, f (-u) = -f u)
    {χ : DirichletCharacter ℂ d} (he : χ.Even) : coeff f χ = 0 := by
  apply CharZero.eq_neg_self_iff.mp
  unfold coeff
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg ((ZMod d)ˣ)) _ _ ?_
  intro u
  change f u * χ ((u⁻¹ : (ZMod d)ˣ) : ZMod d) =
    -(f (-u) * χ (-((u⁻¹ : (ZMod d)ˣ) : ZMod d)))
  rw [ho, he.eval_neg, neg_mul, neg_neg]

private theorem descends_one_step {χ : DirichletCharacter ℂ d} (h : ¬χ.IsPrimitive) :
    ∃ p ∈ d.primeFactors, χ.FactorsThrough (d / p) := by
  obtain ⟨k, hk⟩ := χ.conductor_dvd_level
  have hne : k ≠ 1 := by
    intro he
    rw [he, mul_one] at hk
    exact h hk.symm
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hne
  have hpc : p * χ.conductor ∣ d := by
    rw [Nat.mul_comm p]
    exact dvd_trans (Nat.mul_dvd_mul_left _ hpk) (dvd_of_eq hk.symm)
  have hpd : p ∣ d := dvd_trans (dvd_mul_right _ _) hpc
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, NeZero.ne d⟩,
    χ.factorsThrough_conductor.mono χ (Nat.dvd_div_of_mul_dvd hpc) (Nat.div_dvd_of_dvd hpd)⟩

private theorem coeff_imprimitive (f : (ZMod d)ˣ → ℂ)
    (hz : ∀ (p : ℕ) (hp : p ∈ d.primeFactors) (g : (ZMod (d / p))ˣ → ℂ),
      ∑ u, f u * g (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) u) = 0)
    {χ : DirichletCharacter ℂ d} (hn : ¬χ.IsPrimitive) : coeff f χ = 0 := by
  obtain ⟨p, hp, hm, ψ, heq⟩ := descends_one_step hn
  refine Eq.trans ?_ (hz p hp (fun u => ψ ((u⁻¹ : (ZMod (d / p))ˣ) : ZMod (d / p))))
  unfold coeff
  apply Finset.sum_congr rfl
  intro u _
  rw [heq, changeLevel_eq_cast_of_dvd, ← map_inv, ZMod.unitsMap_val]

/-- An odd function pairing to zero with all pullbacks from each d/p is
a complex linear combination of primitive odd characters of level d. -/
public theorem mem_span_primitive_odd (f : (ZMod d)ˣ → ℂ) (ho : ∀ u, f (-u) = -f u)
    (hz : ∀ (p : ℕ) (hp : p ∈ d.primeFactors) (g : (ZMod (d / p))ˣ → ℂ),
      ∑ u, f u * g (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) u) = 0) :
    f ∈ Submodule.span ℂ (Set.range fun χ : {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ.Odd} =>
      fun u : (ZMod d)ˣ => χ.val u) := by
  classical
  have hcard : (d.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos d)).ne'
  apply (Submodule.smul_mem_iff _ hcard).mp
  rw [← reconstruction f]
  apply Submodule.sum_mem
  intro χ _
  by_cases h : χ.IsPrimitive
  · rcases χ.even_or_odd with he | hodd
    · rw [coeff_even f ho he, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨χ, h, hodd⟩, rfl⟩)
  · rw [coeff_imprimitive f hz h, zero_smul]
    exact Submodule.zero_mem _

/-- Equivalent input using all proper divisors. -/
public theorem mem_span_primitive_odd_of_proper (f : (ZMod d)ˣ → ℂ) (ho : ∀ u, f (-u) = -f u)
    (hz : ∀ {m : ℕ} (hm : m ∣ d), m < d → ∀ g : (ZMod m)ˣ → ℂ,
      ∑ u, f u * g (ZMod.unitsMap hm u) = 0) :
    f ∈ Submodule.span ℂ (Set.range fun χ : {χ : DirichletCharacter ℂ d // χ.IsPrimitive ∧ χ.Odd} =>
      fun u : (ZMod d)ˣ => χ.val u) :=
  mem_span_primitive_odd f ho fun _ hp =>
    hz _ (Nat.div_lt_self (NeZero.pos d) (Nat.prime_of_mem_primeFactors hp).one_lt)

end FourRows
