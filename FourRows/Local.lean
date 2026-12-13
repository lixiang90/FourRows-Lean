import FourRows.Table
import Mathlib.Tactic.IntervalCases

namespace FourRows.CRT

def slot (p q b : ℕ) := positive p q b ∨ positive p q (q-b) ∨ single p q b

structure Hole (p q b c : ℕ) : Prop where
  pos : 0 < c
  lt : c < q
  cop : c.Coprime q
  eq : Nat.ModEq (q/p) c b
  out : ¬ slot p q c
  opp : slot p q (q-c) → single p q (q-c)
  fixed : single p q b → c = q-b

theorem single_not_pos {p q b : ℕ} (h : single p q b) : ¬ positive p q b := by
  simp only [positive, ite_eq_left h.2.1]
  exact fun hp => hp.2.2.ne h.2.2

theorem single_not_neg {p q b : ℕ} (h : single p q b) : ¬ positive p q (q-b) := by
  simp only [positive, ite_eq_left h.2.1]
  have := h.2.2
  omega

theorem pos_not_neg {p q b : ℕ} (hqp : p ∣ q) (hb : b < q)
    (ha : positive p q b) (hh : positive p q (q-b)) : False := by
  by_cases hr : q / p ≤ 2
  · simp only [positive, ite_eq_left hr] at ha hh
    omega
  · simp only [positive, ite_eq_right hr] at ha hh
    have hd : q / p ∣ b + (q - b) := by
      rw [Nat.add_sub_of_le hb.le]
      exact Nat.div_dvd_of_dvd hqp
    have hn : ¬q / p ∣ b := fun h => ha.1.ne' (Nat.mod_eq_zero_of_dvd h)
    have := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hd hn
    omega

/-- For q/p > 2 every positive fibre loses its largest lift. -/
private theorem hole_large_pos {p q b : ℕ} (hp : p.Prime)
    (hpow : ∃ e : ℕ, q = p ^ e) (hqp : p ∣ q) (hpr : p ∣ q / p)
    (hr : 2 < q / p) (ha : positive p q b) : ∃ c, Hole p q b c := by
  let r := q / p
  let w := b % r
  let c := w + (p - 1) * r
  simp only [positive, ite_eq_right (not_le.mpr hr)] at ha
  have hw : 0 < w := ha.1
  have hw₂ : 2 * w < r := ha.2.1
  have hwc : w.Coprime p := ha.2.2.1
  have hsum : (p - 1) * r + r = q := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_le]
    exact Nat.mul_div_cancel' hqp
  have hc : c < q := by unfold c; omega
  have hc' : 0 < c := by unfold c; omega
  have hcop : c.Coprime q := by
    obtain ⟨k, hk⟩ := hpr
    have hk' : (p - 1) * r = p * ((p - 1) * k) := by
      change (p - 1) * (q / p) = _
      rw [hk, mul_left_comm]
    have hcp : c.Coprime p := by
      unfold c
      rw [hk', Nat.coprime_add_mul_left_left]
      exact hwc
    obtain ⟨e, he⟩ := hpow
    rw [he]
    exact hcp.pow_right e
  have hmod : Nat.ModEq r c b :=
    Nat.add_mul_modulus_modEq_iff.mpr (Nat.mod_modEq b r)
  have hpos : ¬positive p q c := by
    simp only [positive, ite_eq_right (not_le.mpr hr)]
    intro h
    apply (not_le.mpr h.2.2.2)
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (Nat.le_add_left _ _)
  have hneg : ¬positive p q (q - c) := by
    simp only [positive, ite_eq_right (not_le.mpr hr)]
    intro h
    have hlt : q - c < r := by unfold c; omega
    have h₂ : 2 * ((q - c) % r) < r := h.2.1
    rw [Nat.mod_eq_of_lt hlt] at h₂
    unfold c at h₂
    omega
  refine ⟨c, hc', hc, hcop, hmod, ?_, ?_, ?_⟩
  · rintro (h | h | h)
    · exact hpos h
    · exact hneg h
    · exact (not_le.mpr hr) h.2.1
  · rintro (h | h | h)
    · exact (hneg h).elim
    · rw [Nat.sub_sub_self hc.le] at h
      exact (hpos h).elim
    · exact h
  · exact fun h => ((not_le.mpr hr) h.2.1).elim

private theorem hole_mirror {p q b c : ℕ} (hr : 2 < q / p) (hb : b < q)
    (h : Hole p q (q - b) c) : Hole p q b (q - c) where
  pos := Nat.sub_pos_of_lt h.lt
  lt := Nat.sub_lt (by omega) h.pos
  cop := (Nat.coprime_self_sub_left h.lt.le).mpr h.cop
  eq := by
    apply h.eq.add_right_cancel
    rw [Nat.sub_add_cancel h.lt.le, Nat.add_sub_of_le hb.le]
  out := fun hs => (not_le.mpr hr) (h.opp hs).2.1
  opp := fun hs => (h.out (by rwa [Nat.sub_sub_self h.lt.le] at hs)).elim
  fixed := fun hs => ((not_le.mpr hr) hs.2.1).elim

/-- At a prime level the missing position is the negative of the single
position. A slot at level two cannot occur. -/
private theorem hole_prime {p b : ℕ} (hp : p.Prime) (hs : slot p p b) :
    ∃ c, Hole p p b c := by
  have hd : p / p = 1 := Nat.div_self hp.pos
  have hn : p ≠ 2 := by
    intro h
    subst p
    simp [slot, positive, single] at hs
  have hp₃ : 3 ≤ p := by have := hp.two_le; omega
  let k := (p - 1) / 2
  have hk : 0 < k := by unfold k; omega
  have hlt : k < p := by unfold k; omega
  have hsing : single p p k := ⟨hn, by omega, rfl⟩
  have hcop : (p - k).Coprime p := by
    apply (Nat.coprime_self_sub_left hlt.le).mpr
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)).symm
  refine ⟨p - k, by omega, by omega, hcop, ?_, ?_, ?_, ?_⟩
  · simp [Nat.ModEq, hd, Nat.mod_one]
  · rw [slot, Nat.sub_sub_self hlt.le]
    rintro (h | h | h)
    · exact single_not_neg hsing h
    · exact single_not_pos hsing h
    · have he : p - k = k := h.2.2
      unfold k at he
      omega
  · rw [Nat.sub_sub_self hlt.le]
    exact fun _ => hsing
  · intro h
    rw [h.2.2]

/-- At every prime power there is a deleted unit in the same reduction
fibre as any retained position. The only unpaired reflection occurs at
the single position in a prime or level-four coordinate. -/
theorem hole_exists {p q b : ℕ} (hp : p.Prime) (hpow : ∃ e : ℕ, q = p ^ e)
    (hqp : p ∣ q) (hb : b < q) (hs : slot p q b) : ∃ c, Hole p q b c := by
  have hr : q / p = 1 ∨ p ∣ q / p := by
    obtain ⟨e, he⟩ := hpow
    cases e with
    | zero =>
      rw [he, pow_zero] at hqp
      exact (hp.not_dvd_one hqp).elim
    | succ e =>
      rw [he, pow_succ, Nat.mul_div_cancel _ hp.pos]
      cases e with
      | zero => exact Or.inl (pow_zero p)
      | succ e => exact Or.inr (dvd_pow_self p (Nat.succ_ne_zero e))
  rcases hr with hr | hr
  · have hq := Nat.mul_div_cancel' hqp
    rw [hr, mul_one] at hq
    subst q
    exact hole_prime hp hs
  by_cases hlarge : 2 < q / p
  · rcases hs with ha | ha | ha
    · exact hole_large_pos hp hpow hqp hr hlarge ha
    · obtain ⟨c, hc⟩ := hole_large_pos hp hpow hqp hr hlarge ha
      exact ⟨q - c, hole_mirror hlarge hb hc⟩
    · exact ((not_le.mpr hlarge) ha.2.1).elim
  · have hq := Nat.mul_div_cancel' hqp
    have hpos : 0 < q / p := Nat.div_pos (Nat.le_of_dvd (by omega) hqp) hp.pos
    have hp' := Nat.le_of_dvd hpos hr
    have hp₂ : p = 2 := by have := hp.two_le; omega
    have hr₂ : q / p = 2 := by omega
    rw [hr₂, hp₂] at hq
    subst p q
    have hb₁ : b = 1 := by
      norm_num [slot, positive, single] at hs
      omega
    subst b
    refine ⟨3, ?_⟩
    constructor <;> first | decide | norm_num [slot, positive, single]

end FourRows.CRT
