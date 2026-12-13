import FourRows.Local
import FourRows.Fiber

/-!
# Signed representatives of table entries

At a prime or level four the single local coordinate is already oriented.
Restricting to the open lower half recovers the point from either sign.
-/

namespace FourRows.CRT

def Word {d : ℕ} (u : GroupAt d) : Prop :=
  (∀ p ∈ d.primeFactors, slot p (ordProj[p] d) (coord p u)) ∧
    ((∃ p ∈ d.primeFactors, positive p (ordProj[p] d) (coord p u) ∧
      ∀ r ∈ d.primeFactors, r < p → single r (ordProj[r] d) (coord r u)) ∨
    (Odd d.primeFactors.card ∧
      ∀ p ∈ d.primeFactors, single p (ordProj[p] d) (coord p u)))

theorem word_iff_oriented {d : ℕ} (u : GroupAt d) :
    Word u ↔ oriented d (u : ZMod d).val := Iff.rfl

private theorem oriented_one_coord (i : Point) (p : ℕ)
    (hs : i.d.primeFactors = {p}) (hq : ordProj[p] i.d = i.d)
    (hr : i.d / p ≤ 2) : oriented i.d i.a := by
  have h₁ := i.pos
  have h₂ := i.half
  have h₃ := i.den_ge
  have ha : i.a < i.d := by omega
  have hm : positive p (ordProj[p] i.d) (i.a % ordProj[p] i.d) ∨
      single p (ordProj[p] i.d) (i.a % ordProj[p] i.d) := by
    rw [hq, Nat.mod_eq_of_lt ha]
    simp only [positive, single, ite_eq_left hr]
    omega
  unfold oriented
  dsimp only
  rw [hs]
  constructor
  · intro r h
    obtain rfl := Finset.mem_singleton.mp h
    exact hm.imp_right Or.inr
  · rcases hm with hp | h
    · refine Or.inl ⟨p, Finset.mem_singleton_self p, hp, ?_⟩
      intro r hr' hlt
      obtain rfl := Finset.mem_singleton.mp hr'
      exact (lt_irrefl _ hlt).elim
    · refine Or.inr ⟨by simp, ?_⟩
      intro r hr'
      obtain rfl := Finset.mem_singleton.mp hr'
      exact h

theorem offered_oriented (i : Point) (h : offered i) :
    oriented i.d i.a ∨ oriented i.d (i.d - i.a) := by
  rcases h with hp | h₄ | h
  · refine Or.inl (oriented_one_coord i i.d hp.primeFactors ?_ ?_)
    · rw [hp.factorization_self, pow_one]
    · rw [Nat.div_self hp.pos]
      decide
  · refine Or.inl (oriented_one_coord i 2 ?_ ?_ ?_)
    · rw [h₄]
      exact Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) Nat.prime_two
    · rw [h₄]
      change 2 ^ ((2 ^ 2 : ℕ).factorization 2) = 2 ^ 2
      rw [Nat.factorization_pow_self Nat.prime_two]
    · rw [h₄]
  · exact h

private theorem word_of_num {d b : ℕ} (h : oriented d b) (hb : b < d)
    (hc : b.Coprime d) : Word (ZMod.unitOfCoprime b hc) := by
  rw [word_iff_oriented, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  exact h

theorem word_exists (i : Point) (h : offered i) :
    ∃ u : GroupAt i.d, Word u ∧
      ((u : ZMod i.d) = (i.a : ZMod i.d) ∨ (u : ZMod i.d) = -(i.a : ZMod i.d)) := by
  have h₁ := i.pos
  have h₂ := i.half
  have ha : i.a < i.d := by omega
  rcases offered_oriented i h with ho | ho
  · exact ⟨_, word_of_num ho ha i.reduced, Or.inl (ZMod.coe_unitOfCoprime _ _)⟩
  · have hc := (Nat.coprime_self_sub_left ha.le).mpr i.reduced
    refine ⟨_, word_of_num ho (by omega) hc, Or.inr ?_⟩
    rw [ZMod.coe_unitOfCoprime, Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]

theorem eq_of_signed {i j : Point} {d : ℕ} (hi : i.d = d) (hj : j.d = d)
    (u : GroupAt d)
    (hu : (u : ZMod d) = (i.a : ZMod d) ∨ (u : ZMod d) = -(i.a : ZMod d))
    (hv : (u : ZMod d) = (j.a : ZMod d) ∨ (u : ZMod d) = -(j.a : ZMod d)) : i = j := by
  have h₁ := i.pos
  have h₂ := i.half
  have h₃ := j.pos
  have h₄ := j.half
  have hs : (i.a : ZMod d) = (j.a : ZMod d) → i.a = j.a := by
    intro h
    have hh := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega : i.a < d), Nat.mod_eq_of_lt (by omega : j.a < d)] at hh
  have hn : (i.a : ZMod d) ≠ -(j.a : ZMod d) := by
    intro h
    have hz : ((i.a + j.a : ℕ) : ZMod d) = 0 := by rw [Nat.cast_add, h, neg_add_cancel]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  apply Point.ext (hi.trans hj.symm)
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hs (hu.symm.trans hv)
  · exact (hn (hu.symm.trans hv)).elim
  · exact (hn (by rw [← hv, hu, neg_neg])).elim
  · exact hs (neg_injective (hu.symm.trans hv))

end FourRows.CRT
