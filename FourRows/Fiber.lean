import FourRows.Table
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace FourRows.CRT

variable {d : ℕ} [NeZero d]
abbrev GroupAt (d : ℕ) := (ZMod d)ˣ

def coord (p : ℕ) (u : GroupAt d) : ℕ := (u : ZMod d).val % ordProj[p] d

omit [NeZero d] in
theorem coord_lt (p : ℕ) (u : GroupAt d) : coord p u < ordProj[p] d :=
  Nat.mod_lt _ (Nat.ordProj_pos d p)

theorem reduced_eq {m : ℕ} (h : m ∣ d) (u v : GroupAt d) :
    ZMod.unitsMap h u = ZMod.unitsMap h v ↔
    Nat.ModEq m (u : ZMod d).val (v : ZMod d).val := by
  rw [← Units.val_inj, ZMod.unitsMap_val, ZMod.unitsMap_val, ZMod.cast_eq_val,
    ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff]

theorem coord_iff (p : ℕ) (u v : GroupAt d) : coord p u = coord p v ↔
    ZMod.unitsMap (Nat.ordProj_dvd d p) u = ZMod.unitsMap (Nat.ordProj_dvd d p) v :=
  (reduced_eq _ u v).symm

theorem mul_coord (p : ℕ) (x a t : GroupAt d) :
    coord p (x * t) = coord p (a * t) ↔ coord p x = coord p a := by
  simp only [coord_iff, map_mul, mul_left_inj]

theorem coord_mul_of_one (p : ℕ) (x t : GroupAt d) (ht : coord p t = coord p (1 : GroupAt d)) :
    coord p (x * t) = coord p x := by
  rw [coord_iff, map_mul, (coord_iff _ _ _).mp ht, map_one, mul_one]

theorem replace_coord (a : GroupAt d) {p : ℕ} (hp : p ∈ d.primeFactors)
    (c : ℕ) (hl : c < ordProj[p] d) (hc : c.Coprime (ordProj[p] d))
    (he : Nat.ModEq ((ordProj[p] d) / p) c (coord p a)) :
    ∃ t : GroupAt d, coord p (a * t) = c ∧
      ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) t = 1 ∧
      ∀ r ∈ d.primeFactors, r ≠ p → coord r t = coord r (1 : GroupAt d) := by
  have hd := NeZero.ne d
  have pp := Nat.prime_of_mem_primeFactors hp
  have hpq := Nat.dvd_ordProj_of_dvd hd pp (Nat.dvd_of_mem_primeFactors hp)
  let q := ordProj[p] d
  let m := ordCompl[p] d
  have hqm : q.Coprime m := (Nat.coprime_ordCompl pp hd).pow_left _
  have hprod : q * m = d := Nat.ordProj_mul_ordCompl_eq_self d p
  have hm : m ∣ d := Nat.ordCompl_dvd _ _
  let b := (a : ZMod d).val
  have hb : b.Coprime d := ZMod.val_coe_unit_coprime a
  obtain ⟨v, hv, hv'⟩ := Nat.chineseRemainder hqm c b
  have hvd : v.Coprime d := by
    rw [← hprod, Nat.coprime_mul_iff_right]
    exact ⟨hv.gcd_eq.trans hc, hv'.gcd_eq.trans (hb.coprime_dvd_right hm)⟩
  let w := ZMod.unitOfCoprime v hvd
  have hw : Nat.ModEq d (w : ZMod d).val v := by
    simp only [w, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.ModEq, Nat.mod_mod]
  refine ⟨a⁻¹ * w, ?_, ?_, ?_⟩
  · rw [mul_inv_cancel_left]
    exact Eq.trans (show coord p w = c % q from ((hw.of_dvd (Nat.ordProj_dvd d p)).trans hv)) (Nat.mod_eq_of_lt hl)
  · have hp' : q / p * m = d / p := by
      apply Nat.eq_div_of_mul_eq_right pp.ne_zero
      rw [← mul_assoc, Nat.mul_div_cancel' hpq, hprod]
    have hbq : Nat.ModEq q (coord p a) b := Nat.mod_mod _ _
    have e : Nat.ModEq (d / p) v b := by
      rw [← hp', ← Nat.modEq_and_modEq_iff_modEq_mul
        (hqm.coprime_dvd_left (Nat.div_dvd_of_dvd hpq))]
      exact ⟨((hv.of_dvd (Nat.div_dvd_of_dvd hpq)).trans he).trans
        (hbq.of_dvd (Nat.div_dvd_of_dvd hpq)), hv'⟩
    have hdv := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [map_mul, map_inv, (reduced_eq hdv w a).mpr ((hw.of_dvd hdv).trans e), inv_mul_cancel]
  · intro r hr hne
    have pr := Nat.prime_of_mem_primeFactors hr
    have hnd : ¬ p ∣ ordProj[r] d := fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq pp pr).mp (pp.dvd_of_dvd_pow h)).symm
    have hrd := Nat.ordProj_dvd d r
    have hrm : ordProj[r] d ∣ m := Nat.dvd_ordCompl_of_dvd_not_dvd hrd hnd
    rw [coord_iff, map_mul, map_inv, (reduced_eq hrd w a).mpr
      (((hw.of_dvd hm).trans hv').of_dvd hrm), inv_mul_cancel, map_one]

def factor (a : GroupAt d) (c : ℕ → ℕ) (u : GroupAt d) (p : ℕ) : ℂ :=
  (if coord p u = coord p a then 1 else 0) - (if coord p u = c p then 1 else 0)

def box (a : GroupAt d) (c : ℕ → ℕ) (u : GroupAt d) : ℂ :=
  ∏ p ∈ d.primeFactors, factor a c u p

/-- A signed pair in a single coordinate kills every function at the level d/p. -/
theorem box_sum (a : GroupAt d) (c : ℕ → ℕ) (p : ℕ) (hp : p ∈ d.primeFactors)
    (hl : c p < ordProj[p] d) (hc : (c p).Coprime (ordProj[p] d))
    (he : Nat.ModEq ((ordProj[p] d)/p) (c p) (coord p a))
    (g : GroupAt (d/p) → ℂ) :
    ∑ u, box a c u * g (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) u) = 0 := by
  obtain ⟨t, hct, ht, ht'⟩ := replace_coord a hp _ hl hc he
  let red := ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  let B := fun u => (∏ r ∈ d.primeFactors.erase p, factor a c u r) * g (red u)
  have hb (u : GroupAt d) : B (u * t) = B u := by
    unfold B
    rw [map_mul, show red t = 1 from ht, mul_one]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    obtain ⟨hne, hrr⟩ := Finset.mem_erase.mp hr
    simp only [factor, coord_mul_of_one r u t (ht' r hrr hne)]
  let test := fun b u => (if coord p u = b then (1 : ℂ) else 0) * B u
  have eq (u : GroupAt d) : box a c u * g (red u) = test (coord p a) u - test (c p) u := by
    unfold box
    rw [← Finset.mul_prod_erase _ _ hp, mul_assoc]
    exact sub_mul _ _ (B u)
  change ∑ u, box a c u * g (red u) = 0
  simp only [eq, Finset.sum_sub_distrib, sub_eq_zero]
  apply Fintype.sum_equiv (Equiv.mulRight t)
  intro u
  change test (coord p a) u = test (c p) (u * t)
  simp only [test, hb, ← hct, mul_coord]

end FourRows.CRT
end
