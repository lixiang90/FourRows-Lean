import FourRows.Table
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite

namespace FourRows.CRT

private theorem residue {n : ℕ} (i : Point) (u : U n) :
    weight n i u = ((u.val * i.a % i.d : ℕ) : ℚ) / i.d - 1 / 2 := by
  unfold weight Point.x
  rw [← mul_div_assoc, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod]

private theorem same {n : ℕ} (i : Point) (u v : U n)
    (h : Nat.ModEq i.d u.val v.val) : weight n i u = weight n i v := by
  rw [residue, residue, show u.val * i.a % i.d = v.val * i.a % i.d from h.mul_right _]

private theorem witness (j : Point)
    (L : (U j.d.factorial → ℚ) →ₗ[ℚ] ℚ)
    (hj : L (weight j.d.factorial j) ≠ 0)
    (hz : ∀ i : Point, i.code < j.code → L (weight j.d.factorial i) = 0) :
    passes j := by
  apply fun h => hj ?_
  change weight j.d.factorial j ∈ LinearMap.ker L
  refine (Submodule.span_le.mpr ?_ : _ ≤ LinearMap.ker L) h
  rintro _ ⟨i, ⟨_, hi⟩, rfl⟩
  exact hz i hi

private def diff {n : ℕ} (u v : U n) : (U n → ℚ) →ₗ[ℚ] ℚ :=
  { toFun := fun f => f u - f v
    map_add' := by intro f g; simp only [Pi.add_apply]; ring
    map_smul' := by intro r f; simp [mul_sub] }

def reciprocal (d : ℕ) (hd : 3 ≤ d) : Point :=
  ⟨d, 1, by decide, by omega, Nat.coprime_one_left _⟩

/-- The new row acts as 2 at p, and as 1 at every smaller denominator. -/
theorem prime_selected {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) :
    selected (reciprocal p h) := by
  let t := (p - 1).factorial
  have ht : p.Coprime t := hp.coprime_factorial_of_lt (by omega)
  obtain ⟨u, hu, hu'⟩ := Nat.chineseRemainder ht 2 1
  have hcop : Nat.Coprime u p.factorial := by
    have fact : p.factorial = p * t := by
      dsimp [t]
      have he := Nat.factorial_succ (p - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)] at he
    rw [fact, Nat.coprime_mul_iff_right]
    constructor
    · change Nat.gcd u p = 1
      rw [hu.gcd_eq]
      exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)).symm
    · change Nat.gcd u t = 1
      rw [hu'.gcd_eq, Nat.gcd_one_left]
  let a : U p.factorial := ⟨u, hcop⟩
  let b : U p.factorial := ⟨1, Nat.coprime_one_left _⟩
  refine ⟨Or.inl hp, witness _ (diff a b) ?_ ?_⟩
  · change weight p.factorial (reciprocal p h) a -
      weight p.factorial (reciprocal p h) b ≠ 0
    rw [residue, residue]
    simp only [reciprocal, a, b, mul_one]
    rw [show u % p = 2 % p from hu, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hpos : (0 : ℚ) < p := by exact_mod_cast hp.pos
    push_cast
    exact sub_ne_zero.mpr (by
      intro e
      have := (div_left_inj' hpos.ne').mp (sub_left_inj.mp e)
      norm_num at this)
  · intro i hi
    have lt : i.d < p := by
      have := Point.before.mp hi
      simp only [reciprocal] at this
      have := i.pos
      omega
    exact sub_eq_zero.mpr (same i a b (hu'.of_dvd
      (Nat.dvd_factorial (by linarith [i.den_ge]) (by omega : i.d ≤ p - 1))))

def quarter : Point := reciprocal 4 (by decide)
def twoFifths : Point := ⟨5, 2, by decide, by decide, by decide⟩

theorem quarter_selected : selected quarter := by
  let a : U 24 := ⟨7, by decide⟩
  let b : U 24 := ⟨1, by decide⟩
  refine ⟨Or.inr (Or.inl rfl), witness _ (diff a b) ?_ ?_⟩
  · change weight 24 quarter a - weight 24 quarter b ≠ 0
    rw [residue, residue]
    norm_num [quarter, reciprocal, a, b]
  · intro i hi
    have h := Point.before.mp hi
    simp only [quarter, reciprocal] at h
    have hd : i.d = 3 := by have := i.pos; have := i.den_ge; omega
    exact sub_eq_zero.mpr (same i a b (by rw [hd]; decide))

private def fifthTest : (U 120 → ℚ) →ₗ[ℚ] ℚ :=
  (diff ⟨13, by decide⟩ ⟨37, by decide⟩) + (diff ⟨1, by decide⟩ ⟨37, by decide⟩)

theorem twoFifths_selected : selected twoFifths := by
  refine ⟨Or.inl (by decide), witness _ fifthTest ?_ ?_⟩
  · change (weight 120 twoFifths ⟨13, _⟩ - weight 120 twoFifths ⟨37, _⟩) +
      (weight 120 twoFifths ⟨1, _⟩ - weight 120 twoFifths ⟨37, _⟩) ≠ 0
    simp only [residue]
    norm_num [twoFifths]
  · intro i hi
    have h := Point.before.mp hi
    simp only [twoFifths] at h
    have h' : i.d = 3 ∧ i.a = 1 ∨ i.d = 4 ∧ i.a = 1 ∨ i.d = 5 ∧ i.a = 1 := by
      have := i.pos
      have := i.half
      omega
    change (weight 120 i ⟨13, _⟩ - weight 120 i ⟨37, _⟩) +
      (weight 120 i ⟨1, _⟩ - weight 120 i ⟨37, _⟩) = 0
    simp only [residue]
    rcases h' with ⟨hd, ha⟩ | ⟨hd, ha⟩ | ⟨hd, ha⟩ <;> norm_num [hd, ha]

theorem unbounded : ∀ bound : ℕ, ∃ i : Index, bound < i.val.d := by
  intro n
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (n+3)
  have h : 3 ≤ p := by omega
  exact ⟨⟨_, prime_selected hp' h⟩, show n < p by omega⟩

instance : Infinite Index := by
  classical
  refine ⟨fun h => ?_⟩
  let _ : Fintype Index := Fintype.ofFinite _
  obtain ⟨i, hi⟩ := unbounded (Finset.univ.sup fun j : Index => j.val.d)
  exact hi.not_ge (Finset.le_sup (f := fun j : Index => j.val.d) (Finset.mem_univ i))

end FourRows.CRT
