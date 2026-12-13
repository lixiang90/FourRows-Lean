import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The proposed rational points, and a separate test on rational weights.
The test has no transcendental constants in its definition. -/

namespace FourRows
open Submodule

@[ext] structure Point where
  d : ℕ
  a : ℕ
  pos : 0 < a
  half : 2 * a < d
  reduced : a.Coprime d

namespace Point

def x (i : Point) : ℚ := (i.a : ℚ) / (i.d : ℚ)
def code (i : Point) : ℕ := i.d ^ 2 + i.a
theorem den_ge (i : Point) : 3 ≤ i.d := by
  have := i.pos
  have := i.half
  omega

theorem before {i j : Point} : i.code < j.code ↔ i.d < j.d ∨ i.d = j.d ∧ i.a < j.a := by
  have mono (r s : Point) (h : r.d < s.d) : r.code < s.code := by
    unfold code
    nlinarith [r.half, Nat.pow_le_pow_left h 2]
  constructor
  · intro h
    rcases lt_trichotomy i.d j.d with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨hh, by simpa [code, hh] using h⟩
    · exact (h.not_ge (mono j i hh).le).elim
  · rintro (h | ⟨h, h'⟩)
    · exact mono _ _ h
    · simpa [code, h] using h'

theorem code_inj : Function.Injective code := by
  intro i j hij
  have hi := not_lt.mpr hij.le
  have hj := not_lt.mpr hij.ge
  rw [before] at hi hj
  ext <;> omega

theorem fract_ne (i : Point) : Int.fract i.x ≠ 0 := by
  have h1 : (0 : ℚ) < i.a := by exact_mod_cast i.pos
  have h2 : (i.a : ℚ) < i.d := by exact_mod_cast (show i.a < i.d by linarith [i.half])
  have h3 : (0 : ℚ) < i.d := h1.trans h2
  have hp : 0 < i.x := div_pos h1 h3
  rw [Int.fract_eq_self.mpr ⟨hp.le, (div_lt_one h3).mpr h2⟩]
  exact hp.ne'

theorem den_dvd (i : Point) : i.x.den ∣ i.d := by
  have h := Rat.den_dvd i.a i.d
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

end Point

namespace CRT

/-- Positive side of a pair in the local quotient. -/
def positive (p q b : ℕ) : Prop :=
  let r := q / p
  if r ≤ 2 then q ≠ 2 ∧ 0 < b ∧ b < (q - 1) / 2
  else 0 < b % r ∧ 2 * (b % r) < r ∧ (b % r).Coprime p ∧ b / r < p - 1

def single (p q b : ℕ) : Prop :=
  q ≠ 2 ∧ q / p ≤ 2 ∧ b = (q - 1) / 2

def oriented (d b : ℕ) : Prop :=
  let q := fun p => p ^ d.factorization p
  let S := d.primeFactors
  let pos := fun p => positive p (q p) (b % q p)
  let neg := fun p => positive p (q p) (q p - b % q p)
  let one := fun p => single p (q p) (b % q p)
  (∀ p ∈ S, pos p ∨ neg p ∨ one p) ∧
    ((∃ p ∈ S, pos p ∧ ∀ r ∈ S, r < p → one r) ∨
      (Odd S.card ∧ ∀ p ∈ S, one p))

/-- Shortcuts for the prime layers and for 1/4. The other layers check
both possible orientations of the numerator, then take the reflected half. -/
def offered (i : Point) : Prop :=
  i.d.Prime ∨ i.d = 4 ∨ oriented i.d i.a ∨ oriented i.d (i.d - i.a)

abbrev U (n : ℕ) := {u : ℕ // Nat.Coprime u n}
def weight (n : ℕ) (i : Point) (u : U n) : ℚ := Int.fract (u.val * i.x) - 1 / 2

def passes (j : Point) : Prop :=
  let n := j.d.factorial
  weight n j ∉ span ℚ (weight n '' {i | offered i ∧ i.code < j.code})

def selected (j : Point) : Prop := offered j ∧ passes j
abbrev Index := {i : Point // selected i}
def arg (i : Index) := i.val.x

/-- At a largest index with nonzero coefficient the proposed relation
would express its column in the span of the earlier columns. -/
theorem independent {V : Type} [AddCommGroup V] [Module ℚ V] (v : Point → V)
    (eval : ∀ n : ℕ, 0 < n → V →ₗ[ℚ] (U n → ℚ))
    (he : ∀ n hn i, i.d ∣ n → eval n hn (v i) = weight n i) :
    LinearIndependent ℚ (fun i : Index => v i.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c h i hi
  by_contra hne
  obtain ⟨j, hj, hmax⟩ := (s.filter (fun k => c k ≠ 0)).exists_max_image
    (fun k => k.val.code) ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨hjs, hcj⟩ := Finset.mem_filter.mp hj
  let n := j.val.d.factorial
  let L := eval n (Nat.factorial_pos _)
  let W := span ℚ (weight n '' {k | offered k ∧ k.code < j.val.code})
  have hrest : L (∑ k ∈ s.erase j, c k • v k.val) ∈ W := by
    rw [map_sum]
    refine W.sum_mem fun k hk => ?_
    obtain ⟨hne', hks⟩ := Finset.mem_erase.mp hk
    by_cases hz : c k = 0
    · simp [hz]
    have hlt : k.val.code < j.val.code :=
      lt_of_le_of_ne (hmax k (Finset.mem_filter.mpr ⟨hks, hz⟩))
        (fun e => hne' (Subtype.ext (Point.code_inj e)))
    have hd : k.val.d ≤ j.val.d := by have := Point.before.mp hlt; omega
    have hdv : k.val.d ∣ n := Nat.dvd_factorial (by linarith [k.val.den_ge]) hd
    rw [map_smul, show L (v k.val) = _ from he n _ k.val hdv]
    exact W.smul_mem _ (subset_span ⟨k.val, ⟨k.property.1, hlt⟩, rfl⟩)
  rw [← Finset.add_sum_erase _ _ hjs, add_eq_zero_iff_eq_neg] at h
  have hh : L (c j • v j.val) ∈ W := by rw [h, map_neg]; exact W.neg_mem hrest
  have hdv : j.val.d ∣ n := Nat.dvd_factorial (by linarith [j.val.den_ge]) le_rfl
  rw [map_smul, show L (v j.val) = _ from he n _ j.val hdv] at hh
  exact j.property.2 ((W.smul_mem_iff hcj).mp hh)

end CRT
end FourRows
