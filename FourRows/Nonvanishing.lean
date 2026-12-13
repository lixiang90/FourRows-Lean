module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith

/-! The first Bernoulli coefficient of a primitive odd Dirichlet character.

At s = 0 the Hurwitz zeta evaluation needs an argument separate from the
negative-integer formulas. Subtract linear interpolation on each unit
interval. The resulting series is holomorphic in a disk containing 0 and
a neighborhood of 2, and each summand vanishes at 0.
-/

open Set Complex HurwitzZeta

namespace FourRows

noncomputable section

private lemma interp_bound {f g h : ℝ → ℂ} {C : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (h t) t)
    (hC : 0 ≤ C) (hh : ∀ t ∈ Ico (0 : ℝ) 1, ‖h t‖ ≤ C)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖f x - f 0 - (x : ℂ) * (f 1 - f 0)‖ ≤ 2 * C := by
  have dg (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g t - g 0‖ ≤ C := by
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hg t ht).hasDerivWithinAt) hh t (Ico_subset_Icc_self ht)
    exact hb.trans (by simpa using mul_le_of_le_one_right hC ht.2.le)
  let r := fun t : ℝ => f t - t • g 0
  have dr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt r (g t - g 0) (Icc 0 1) t := by
    have hp : HasDerivAt (fun u : ℝ => u • g 0) (g 0) t := by
      simpa using (hasDerivAt_id t).smul_const (g 0)
    exact ((hf t ht).sub hp).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖r t - r 0‖ ≤ C := by
    have w := norm_image_sub_le_of_norm_deriv_le_segment' dr dg t ht
    exact w.trans (by simpa using mul_le_of_le_one_right hC ht.2)
  have he : f x - f 0 - (x : ℂ) * (f 1 - f 0) =
      (r x - r 0) - (x : ℂ) * (r 1 - r 0) := by
    simp only [r, Complex.real_smul, ofReal_zero, ofReal_one]
    ring
  rw [he, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hb x hx) ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (hb 1 (by simp))

private lemma pow_shift_deriv {a t : ℝ} (ha : 0 < a + t) (w : ℂ) :
    HasDerivAt (fun y : ℝ => ((a + y : ℝ) : ℂ) ^ w)
      (w * ((a + t : ℝ) : ℂ) ^ (w - 1)) t := by
  have h : HasDerivAt (fun z : ℂ => z ^ w)
      (w * ((a + t : ℝ) : ℂ) ^ (w - 1)) ((a + t : ℝ) : ℂ) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id ((a + t : ℝ) : ℂ)).cpow_const (c := w)
      (Complex.ofReal_mem_slitPlane.mpr ha)
  simpa only [Function.comp_def, id_eq, one_smul] using h.comp_ofReal.scomp t ((hasDerivAt_id t).const_add a)

private def zetaBall : Set ℂ := Metric.ball 1 (3 / 2)

private def term (x : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  let a : ℝ := n + 1
  ((a + x : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s) -
    (x : ℂ) * (((a + 1 : ℝ) : ℂ) ^ (-s) - (a : ℂ) ^ (-s))

private lemma term_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (s : ℂ) (hs : s ∈ zetaBall) :
    ‖term x n s‖ ≤ 24 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
  let a : ℝ := n + 1
  let B := a ^ (-(3 / 2) : ℝ)
  have ha : 1 ≤ a := by simp [a]
  have hb : 0 ≤ B := Real.rpow_nonneg (by linarith) _
  have hs' : ‖s - 1‖ < 3 / 2 := by simpa [zetaBall, Metric.mem_ball, dist_eq_norm] using hs
  have hre : -(1 / 2) < s.re := by
    have h := (abs_le.mp (Complex.abs_re_le_norm (s - 1))).1
    rw [sub_re, one_re] at h
    linarith
  have hsz : ‖-s‖ ≤ 3 := by
    rw [norm_neg]
    have h := norm_add_le (s - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hs1 : ‖-s - 1‖ ≤ 4 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < a + t := by linarith [ht.1]
  have h := interp_bound (f := fun t => ((a + t : ℝ) : ℂ) ^ (-s))
    (g := fun t => -s * ((a + t : ℝ) : ℂ) ^ (-s - 1))
    (h := fun t => -s * ((-s - 1) * ((a + t : ℝ) : ℂ) ^ (-s - 1 - 1)))
    (fun t ht => pow_shift_deriv (hd t ht) _)
    (fun t ht => (pow_shift_deriv (hd t ht) _).const_mul _)
    (show 0 ≤ 12 * B by positivity) (by
      intro t ht
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hd t (Ico_subset_Icc_self ht))]
      have he : (a + t) ^ (-s - 1 - 1).re ≤ B := by
        refine (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ a + t by linarith [ht.1])
            (show (-s - 1 - 1).re ≤ -(3 / 2) by simp only [sub_re, neg_re, one_re]; linarith)).trans ?_
        exact Real.rpow_le_rpow_of_nonpos (by linarith : 0 < a) (le_add_of_nonneg_right ht.1)
          (by norm_num)
      calc
        _ ≤ 3 * (4 * B) := by
          have ht0 := hd t (Ico_subset_Icc_self ht)
          gcongr
        _ = _ := by ring) hx
  rw [show (24 : ℝ) = 2 * 12 by norm_num, mul_assoc]
  simpa only [term, add_zero, B, a] using h

private lemma term_sum {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' n, term x n s) =
      hurwitzZeta x s - hurwitzZeta 0 s - (x : ℂ) ^ (-s) + x := by
  have h₁ := hasSum_hurwitzZeta_of_one_lt_re (a := 1) (by simp) hs
  rw [AddCircle.coe_period, hurwitzZeta_zero] at h₁
  have h₂ := (hasSum_nat_add_iff' 1).mpr h₁
  have hₓ := (hasSum_nat_add_iff' 1).mpr (hasSum_hurwitzZeta_of_one_lt_re hx hs)
  have h := (hₓ.sub h₁).sub ((h₂.sub h₁).mul_left (x : ℂ))
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, ofReal_one, one_cpow, div_one] at h
  rw [hurwitzZeta_zero]
  convert h.tsum_eq using 1
  · apply tsum_congr
    intro n
    simp [term, cpow_neg, one_div]
  · rw [cpow_neg]
    ring

/-- The value at zero for the representative in (0,1]. -/
public theorem hurwitz_at_zero {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    hurwitzZeta x 0 = 1 / 2 - (x : ℂ) := by
  have hp (r : ℝ) (hr : 0 < r) :
      Differentiable ℂ (fun z : ℂ => (r : ℂ) ^ (-z)) :=
    differentiable_id.neg.const_cpow (.inl (ofReal_ne_zero.mpr hr.ne'))
  have hd (n : ℕ) : DifferentiableOn ℂ (term x n) zetaBall := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    exact (((hp _ (add_pos hn hx.1)).sub (hp _ hn)).sub
      (((hp _ (add_pos hn one_pos)).sub (hp _ hn)).const_mul (x : ℂ))).differentiableOn
  have hu : Summable (fun n : ℕ => 24 * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)) := by
    have h := (Real.summable_nat_rpow (p := -(3 / 2))).mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr h).mul_left (24 : ℝ)
  have ho : IsOpen zetaBall := Metric.isOpen_ball
  have hl := (Complex.differentiableOn_tsum_of_summable_norm hu hd ho
    (term_bound (Ioc_subset_Icc_self hx))).analyticOnNhd ho
  have hr := (((differentiable_hurwitzZeta_sub_hurwitzZeta x 0).sub
      (hp x hx.1)).add_const (x : ℂ)).differentiableOn.analyticOnNhd ho
  have hc : IsPreconnected zetaBall := (convex_ball (1 : ℂ) (3 / 2)).isPreconnected
  have h₂ : (2 : ℂ) ∈ zetaBall := by
    rw [zetaBall, Metric.mem_ball, dist_eq_norm, show (2 : ℂ) - 1 = 1 by norm_num, norm_one]
    norm_num
  have h₀ : (0 : ℂ) ∈ zetaBall := by norm_num [zetaBall, Metric.mem_ball]
  have h := hl.eqOn_of_preconnected_of_eventuallyEq hr hc h₂ (by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    exact term_sum (Ioc_subset_Icc_self hx) hz) h₀
  simp [term, hurwitzZeta_zero, riemannZeta_zero, Pi.sub_apply] at h
  linear_combination -h

open DirichletCharacter

variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}

omit [NeZero d] in
private lemma odd_ne_one (ho : χ.Odd) : χ ≠ 1 := by
  intro he
  apply ho.not_even
  rw [he]
  exact MulChar.one_apply isUnit_one.neg

/-- Apply the functional equation to the inverse character at 0. This way
no division by a Gauss sum, or separate root-number estimate, is needed. -/
public theorem odd_primitive_L_zero (hp : χ.IsPrimitive) (ho : χ.Odd) :
    DirichletCharacter.LFunction χ 0 ≠ 0 := by
  have hd : d ≠ 1 := fun h => odd_ne_one ho (level_one' χ h)
  have hp' : χ⁻¹.IsPrimitive := by
    rw [isPrimitive_def, conductor_inv]
    exact hp
  intro h
  rw [LFunction_eq_completed_div_gammaFactor χ 0 (.inr hd), ho.gammaFactor_def,
    zero_add, Gammaℝ_one, div_one] at h
  have hf := hp'.completedLFunction_one_sub 0
  rw [sub_zero, inv_inv, h, mul_zero] at hf
  apply LFunction_apply_one_ne_zero (inv_ne_one.mpr (odd_ne_one ho))
  rw [LFunction_eq_completed_div_gammaFactor _ 1 (.inl one_ne_zero), hf, zero_div]

/-- The first centered Bernoulli coefficient on the finite unit group. -/
public theorem primitive_odd_sum_ne_zero (hp : χ.IsPrimitive) (ho : χ.Odd) :
    (∑ u : (ZMod d)ˣ, χ u * ((((u : ZMod d).val : ℂ) / d) - 1 / 2)) ≠ 0 := by
  have hd : d ≠ 1 := fun h => odd_ne_one ho (level_one' χ h)
  let : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr hd
  have he : (∑ u : (ZMod d)ˣ, χ u * ((((u : ZMod d).val : ℂ) / d) - 1 / 2)) =
      -DirichletCharacter.LFunction χ 0 := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction, neg_zero, cpow_zero,
      one_mul, ← Finset.sum_neg_distrib]
    refine Fintype.sum_of_injective (fun u : (ZMod d)ˣ => (u : ZMod d))
      Units.val_injective _ _ ?_ ?_
    · intro j hj
      have hu : ¬IsUnit j := fun h => hj ⟨h.unit, h.unit_spec⟩
      rw [χ.map_nonunit hu, zero_mul, neg_zero]
    · intro u
      have hx : ((u : ZMod d).val / d : ℝ) ∈ Ioc 0 1 := by
        have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
        exact ⟨div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr u.ne_zero)) hd',
          (div_le_one hd').mpr (Nat.cast_le.mpr (ZMod.val_lt _).le)⟩
      rw [ZMod.toAddCircle_apply, hurwitz_at_zero hx, ofReal_div, ofReal_natCast, ofReal_natCast]
      ring
  exact he.trans_ne (neg_ne_zero.mpr (odd_primitive_L_zero hp ho))

#print axioms hurwitz_at_zero
#print axioms odd_primitive_L_zero
#print axioms primitive_odd_sum_ne_zero

end
end FourRows
