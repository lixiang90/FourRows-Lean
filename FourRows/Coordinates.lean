import FourRows.Local
import FourRows.Fiber

noncomputable section
namespace FourRows.CRT

variable {d : ℕ} [NeZero d]

theorem prime_coord {p : ℕ} (hp : p ∈ d.primeFactors) : p ∣ ordProj[p] d :=
  Nat.dvd_ordProj_of_dvd (NeZero.ne d) (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)

theorem coord_neg {p : ℕ} (hp : p ∈ d.primeFactors) (u : GroupAt d) :
    coord p (-u) = ordProj[p] d - coord p u := by
  let q := ordProj[p] d
  have hq : 1 < q := lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
    (Nat.le_of_dvd (Nat.ordProj_pos d p) (prime_coord hp))
  let _ : NeZero q := ⟨by omega⟩
  let _ : Fact (1 < q) := ⟨hq⟩
  have eq (v : GroupAt d) :
      coord p v = ((ZMod.unitsMap (Nat.ordProj_dvd d p) v : (ZMod q)ˣ) : ZMod q).val := by
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
    rfl
  let w : (ZMod q)ˣ := ZMod.unitsMap (Nat.ordProj_dvd d p) u
  have e : ZMod.unitsMap (Nat.ordProj_dvd d p) (-u) = -w := by
    apply Units.ext
    change ZMod.castHom (Nat.ordProj_dvd d p) (ZMod q) (-(u : ZMod d)) = -ZMod.castHom (Nat.ordProj_dvd d p) (ZMod q) (u : ZMod d)
    rw [map_neg]
  rw [eq, e, Units.val_neg, eq]
  let _ : NeZero (w : ZMod q) := ⟨w.ne_zero⟩
  exact ZMod.val_neg_of_ne_zero _

theorem coord_injective {a b : GroupAt d}
    (h : ∀ p ∈ d.primeFactors, coord p a = coord p b) : a = b := by
  have go (x y : GroupAt d) (hle : (x : ZMod d).val ≤ (y : ZMod d).val)
      (he : ∀ p ∈ d.primeFactors, coord p x = coord p y) : x = y := by
    have hm : Nat.ModEq d (x : ZMod d).val (y : ZMod d).val := by
      apply (Nat.modEq_iff_dvd' hle).mpr
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
      intro p k hp hk
      rcases k.eq_zero_or_pos with rfl | hk'
      · simp
      have hm := Nat.mem_primeFactors.mpr
        ⟨hp,(dvd_pow_self p hk'.ne').trans hk,NeZero.ne d⟩
      have hu : Nat.ModEq (ordProj[p] d) (x : ZMod d).val (y : ZMod d).val := he p hm
      exact ((hp.pow_dvd_iff_dvd_ordProj (NeZero.ne d)).mp hk).trans hu.dvd'
    apply Units.ext
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  rcases le_total (a : ZMod d).val (b : ZMod d).val with hl|hl
  · exact go a b hl h
  exact (go b a hl fun p hp => (h p hp).symm).symm

def singles (a : GroupAt d) : Finset ℕ := by
  classical
  exact d.primeFactors.filter (fun p => single p (ordProj[p] d) (coord p a))

omit [NeZero d] in
theorem mem_singles {p : ℕ} {a : GroupAt d} :
    p ∈ singles a ↔ p ∈ d.primeFactors ∧ single p (ordProj[p] d) (coord p a) := by
  classical
  exact Finset.mem_filter

def holes (a : GroupAt d) (c : ℕ → ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, Hole p (ordProj[p] d) (coord p a) (c p)

theorem choose_holes (a : GroupAt d)
    (h : ∀ p ∈ d.primeFactors, slot p (ordProj[p] d) (coord p a)) : ∃ c, holes a c := by
  classical
  have e (p : ℕ) : ∃ c, p ∈ d.primeFactors → Hole p (ordProj[p] d) (coord p a) c := by
    by_cases hp : p ∈ d.primeFactors
    · obtain ⟨c,hc⟩ := hole_exists (Nat.prime_of_mem_primeFactors hp)
        ⟨_,rfl⟩ (prime_coord hp) (coord_lt p a) (h p hp)
      exact ⟨c, fun _ => hc⟩
    exact ⟨0,fun hh => (hp hh).elim⟩
  exact ⟨fun p => (e p).choose, fun p => (e p).choose_spec⟩

omit [NeZero d] in
theorem box_support {a u : GroupAt d} {c : ℕ → ℕ} (h : box a c u ≠ 0) :
    ∀ p ∈ d.primeFactors, coord p u = coord p a ∨ coord p u = c p := by
  intro p hp
  by_contra! he
  apply h
  exact Finset.prod_eq_zero hp (by simp [factor, he.1, he.2])

end FourRows.CRT
end
