import FourRows.Table
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Projecting the row weights onto a primitive character

All denominators are read on units modulo one common multiple. A nonzero
projection of a column of denominator e forces the character to factor
through e. This also eliminates e < d when e does not divide d.
-/

namespace FourRows.CRT

open DirichletCharacter

noncomputable section

private def saw {d : ℕ} (u : (ZMod d)ˣ) : ℂ :=
  ((u : ZMod d).val : ℂ) / d - 1 / 2

private def rep {n : ℕ} (g : (ZMod n)ˣ) : U n :=
  ⟨(g : ZMod n).val, ZMod.val_coe_unit_coprime g⟩

private theorem weight_eq_saw {n e : ℕ} [NeZero n] (he : e ∣ n)
    (a : ℕ) (ha : Nat.Coprime a e) (g : (ZMod n)ˣ) :
    ((Int.fract (((rep g).val : ℚ) * (a / (e : ℚ))) - 1 / 2 : ℚ) : ℂ) =
      saw (ZMod.unitsMap he g * ZMod.unitOfCoprime a ha) := by
  rw [← mul_div_assoc, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod]
  simp only [rep, saw, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one,
    Rat.cast_ofNat, Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.unitsMap_val,
    ZMod.cast_eq_val, ← Nat.cast_mul, ZMod.val_natCast]

/-- Pulling back a sum under a surjective group homomorphism preserves
nonvanishing. Double counting avoids choosing an enumeration of the fibres. -/
private theorem sum_pullback_ne_zero {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (p : G →* H) (hp : Function.Surjective p) (f : H → ℂ) (hf : ∑ u, f u ≠ 0) :
    ∑ g, f (p g) ≠ 0 := by
  intro h
  have h₁ (u : H) : ∑ g, f (u * p g) = 0 := by
    obtain ⟨t, rfl⟩ := hp u
    refine Eq.trans ?_ h
    exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ (by intro g; simp)
  have h₂ (g : G) : ∑ u, f (u * p g) = ∑ u, f u :=
    Fintype.sum_equiv (Equiv.mulRight (p g)) _ _ (by intro u; rfl)
  have h₃ : ∑ u, ∑ g, f (u * p g) = 0 := by simp only [h₁, Finset.sum_const_zero]
  rw [Finset.sum_comm] at h₃
  simp only [h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₃
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hf) h₃

/-- If a function is constant on fibres of the map to units modulo e, its
pairing with a character of conductor not dividing e is zero. -/
theorem sum_eq_zero_of_conductor_not_dvd {n e : ℕ} [NeZero n]
    (ψ : DirichletCharacter ℂ n) (he : e ∣ n) (hc : ¬ ψ.conductor ∣ e)
    (f : (ZMod e)ˣ → ℂ) :
    ∑ g : (ZMod n)ˣ, ψ (g : ZMod n) * f (ZMod.unitsMap he g) = 0 := by
  by_contra h
  apply hc
  apply ψ.conductor_dvd_of_mem_conductorSet
  apply (factorsThrough_iff_ker_unitsMap he).mpr
  intro t ht
  rw [MonoidHom.mem_ker] at ht ⊢
  apply Units.ext
  rw [MulChar.coe_toUnitHom, Units.val_one]
  apply mul_right_cancel₀ h
  rw [one_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
  intro g
  simp only [show Equiv.mulLeft t g = t * g from rfl, Units.val_mul, map_mul,
    ht, one_mul, mul_assoc]

private def total {d n : ℕ} [NeZero n] (hd : d ∣ n) (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ g : (ZMod n)ˣ, changeLevel hd χ (g : ZMod n) * saw (ZMod.unitsMap hd g)

private theorem total_ne_zero {d n : ℕ} [NeZero d] [NeZero n] (hd : d ∣ n)
    (χ : DirichletCharacter ℂ d)
    (hnv : ∑ u : (ZMod d)ˣ, χ (u : ZMod d) * saw u ≠ 0) :
    total hd χ ≠ 0 := by
  have h := sum_pullback_ne_zero (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd)
    (fun u => χ (u : ZMod d) * saw u) hnv
  simpa only [total, changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val] using h

private theorem shift_top {d n : ℕ} [NeZero n] (hd : d ∣ n)
    (χ : DirichletCharacter ℂ d) (a : (ZMod d)ˣ) :
    χ (a : ZMod d) * (∑ g : (ZMod n)ˣ, changeLevel hd χ (g : ZMod n) *
      saw (ZMod.unitsMap hd g * a)) = total hd χ := by
  obtain ⟨t, ht⟩ := ZMod.unitsMap_surjective hd a
  have ht' : changeLevel hd χ (t : ZMod n) = χ (a : ZMod d) := by
    rw [changeLevel_eq_cast_of_dvd, ← ZMod.unitsMap_val hd t, ht]
  rw [Finset.mul_sum, total]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
  intro g
  simp only [show Equiv.mulLeft t g = t * g from rfl, Units.val_mul, map_mul,
    ht, ht', mul_assoc]
  rw [mul_comm a]

private def project {d n : ℕ} [NeZero n] (hd : d ∣ n) (χ : DirichletCharacter ℂ d) :
    (U n → ℚ) →ₗ[ℚ] ℂ where
  toFun f := (∑ g : (ZMod n)ˣ, changeLevel hd χ (g : ZMod n) * (f (rep g) : ℂ)) /
    total hd χ
  map_add' f h := by
    simp only [Pi.add_apply, Rat.cast_add, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, RingHom.id_apply, Rat.smul_def,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Fintype.sum_congr _ _ (fun g => mul_left_comm _ _ _)

private theorem project_value {d n e : ℕ} [NeZero n] (hd : d ∣ n)
    (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (ht : total hd χ ≠ 0)
    (he : e ∣ n) (he₀ : 0 < e) (hle : e ≤ d) (a : ℕ) (ha : Nat.Coprime a e) :
    project hd χ (fun u => Int.fract ((u.val : ℚ) * (a / (e : ℚ))) - 1 / 2) =
      if e = d then (χ (a : ZMod d))⁻¹ else 0 := by
  simp only [project, LinearMap.coe_mk, AddHom.coe_mk, weight_eq_saw he a ha]
  split
  · next h =>
      subst e
      have H := shift_top hd χ (ZMod.unitOfCoprime a ha)
      rw [ZMod.coe_unitOfCoprime] at H
      have hχ : χ (a : ZMod d) ≠ 0 := left_ne_zero_of_mul (H.trans_ne ht)
      rw [div_eq_iff ht, ← H, inv_mul_cancel_left₀ hχ]
  · next h =>
      have hc : ¬ (changeLevel hd χ).conductor ∣ e := by
        rw [conductor_changeLevel, hp]
        exact fun hdiv => h (le_antisymm hle (Nat.le_of_dvd he₀ hdiv))
      rw [sum_eq_zero_of_conductor_not_dvd _ he hc
        (fun u => saw (u * ZMod.unitOfCoprime a ha)), zero_div]

/-- Projection onto an individual primitive odd character at the largest
denominator. Nonvanishing of the first moment supplies the normalization. -/
theorem exists_projection {d : ℕ} [NeZero d] (hd : 3 ≤ d) (χ : DirichletCharacter ℂ d)
    (hp : χ.IsPrimitive) (_ho : χ.Odd)
    (hnv : ∑ u : (ZMod d)ˣ, χ (u : ZMod d) *
      ((((u : ZMod d).val : ℂ) / d) - 1 / 2) ≠ 0) :
    ∃ L : (U d.factorial → ℚ) →ₗ[ℚ] ℂ, ∀ i : Point, i.d ≤ d →
      L (weight d.factorial i) = if i.d = d then (χ (i.a : ZMod d))⁻¹ else 0 := by
  let : NeZero d.factorial := ⟨Nat.factorial_ne_zero d⟩
  have h := Nat.dvd_factorial (show 0 < d by omega) le_rfl
  refine ⟨project h χ, fun i hi => ?_⟩
  have hi₀ : 0 < i.d := lt_of_lt_of_le (by decide : 0 < 3) i.den_ge
  exact project_value h χ hp (total_ne_zero h χ hnv) (Nat.dvd_factorial hi₀ hi)
    hi₀ hi i.a i.reduced

/-- Applying the preceding projection to the inverse character yields χ(a). -/
theorem exists_projection_direct {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (χ : DirichletCharacter ℂ d) (hp : χ.IsPrimitive) (ho : χ.Odd)
    (hnv : ∀ ψ : DirichletCharacter ℂ d, ψ.IsPrimitive → ψ.Odd →
      ∑ u : (ZMod d)ˣ, ψ (u : ZMod d) * ((((u : ZMod d).val : ℂ) / d) - 1 / 2) ≠ 0) :
    ∃ L : (U d.factorial → ℚ) →ₗ[ℚ] ℂ, ∀ i : Point, i.d ≤ d →
      L (weight d.factorial i) = if i.d = d then χ (i.a : ZMod d) else 0 := by
  have hp' : χ⁻¹.IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]
    exact hp
  have ho' : χ⁻¹.Odd := by
    rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', show χ (-1) = -1 from ho]
    simp
  obtain ⟨L, hL⟩ := exists_projection hd χ⁻¹ hp' ho' (hnv _ hp' ho')
  exact ⟨L, fun i hi => by simpa only [MulChar.inv_apply_eq_inv', inv_inv] using hL i hi⟩

end
end FourRows.CRT
