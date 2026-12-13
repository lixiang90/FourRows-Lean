module

public import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-!
# Rational weights for Gamma labels

The constant label of π can be separated by evaluating at the identity
and complex conjugation. All labels in a finite family are read on a single
cyclotomic quotient once its modulus is divisible by every denominator.
-/

@[expose] public section
noncomputable section

namespace FourRows

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential

variable {ι : Type}

/-- A linear map kills the constant column and recovers each centered weight. -/
private def centerGamma : (GammaGal → ℚ) →ₗ[ℚ] (GammaGal → ℚ) where
  toFun f g := (f 1 + f GammaGal.conj) / 2 - f g
  map_add' f h := by
    funext g
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext g
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

private theorem centerGamma_comp (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n) :
    centerGamma ∘ (fun i => gammaLabel (x i)) =
      fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2 := by
  funext i g
  change (gammaLabel (x i) 1 + gammaLabel (x i) GammaGal.conj) / 2 -
    gammaLabel (x i) g = _
  rw [gammaLabel_id, gammaLabel_conj (rat_noninteger_iff.mp (hx i)), gammaLabel]
  ring

/-- Include π by separating its constant label from the centered columns. -/
theorem piGamma_labels_li_of_centered (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n)
    (hw : LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2)) :
    LinearIndependent ℚ (fun i : Option ι =>
      i.elim (1 : GammaGal → ℚ) (fun j => gammaLabel (x j))) := by
  let f : ι → GammaGal → ℚ := fun i => gammaLabel (x i)
  have h : LinearIndependent ℚ (centerGamma ∘ f) := by
    rw [← centerGamma_comp x hx] at hw
    exact hw
  apply linearIndependent_option.mpr
  refine ⟨LinearIndependent.of_comp centerGamma h, ?_⟩
  change (1 : GammaGal → ℚ) ∉ Submodule.span ℚ (Set.range f)
  rw [← Finsupp.range_linearCombination]
  rintro ⟨c, hc⟩
  have hz : centerGamma 1 = 0 := by
    funext g
    change ((1 : ℚ) + 1) / 2 - 1 = 0
    ring
  have hc0 : c = 0 := by
    apply (show Function.Injective (Finsupp.linearCombination ℚ (centerGamma ∘ f)) from h)
    rw [← Finsupp.apply_linearCombination, hc, hz, map_zero]
  rw [hc0, map_zero] at hc
  exact zero_ne_one hc

/-- Centering is reversible for independence once π has its own column. -/
theorem piGamma_labels_li_iff_centered (x : ι → ℚ) (hx : ∀ i, ¬ ∃ n : ℤ, x i = n) :
    LinearIndependent ℚ (fun i : Option ι =>
      i.elim (1 : GammaGal → ℚ) (fun j => gammaLabel (x j))) ↔
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) := by
  refine ⟨fun h => ?_, piGamma_labels_li_of_centered x hx⟩
  let f : ι → GammaGal → ℚ := fun i => gammaLabel (x i)
  let V := Submodule.span ℚ (Set.range f)
  rw [linearIndependent_option] at h
  change LinearIndependent ℚ f ∧ (1 : GammaGal → ℚ) ∉ V at h
  have hker (v : GammaGal → ℚ) (hv : v ∈ V) (hv0 : centerGamma v = 0) : v = 0 := by
    let a := (v 1 + v GammaGal.conj) / 2
    have he : v = a • (1 : GammaGal → ℚ) := by
      funext g
      simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact (sub_eq_zero.mp (congrFun hv0 g : a - v g = 0)).symm
    rw [he] at hv ⊢
    by_cases ha : a = 0
    · rw [ha, zero_smul]
    · have hc := V.smul_mem a⁻¹ hv
      rw [inv_smul_smul₀ ha] at hc
      exact (h.2 hc).elim
  rw [← centerGamma_comp x hx]
  apply h.1.map_injOn centerGamma
  intro a ha b hb hab
  exact sub_eq_zero.mp (hker (a - b) (V.sub_mem ha hb) (by rw [map_sub, hab, sub_self]))

/-- An automorphism acting by a power on the chosen primitive root acts
by the same power on all roots of unity whose orders divide N. -/
theorem cycFrac_eq_mul_of_pow {N u : ℕ} (hN : 0 < N) (σ : GammaGal)
    (hσ : σ (cisQ (1 / N)) = cisQ (1 / N) ^ u)
    (x : ℚ) (hx : x.den ∣ N) : cycFrac σ x = Int.fract (u * x) := by
  let : NeZero N := ⟨hN.ne'⟩
  refine cycFrac_eq σ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ?_
  have hp : IsPrimitiveRoot (cisQ x : ℂ) x.den := Complex.isPrimitiveRoot_exp_rat x
  have hpow : cisQ x ^ N = 1 := Subtype.ext ((hp.pow_eq_one_iff_dvd N).mpr hx)
  obtain ⟨a, _, ha⟩ := (cisQ_primitive N).eq_pow_of_pow_eq_one hpow
  rw [cisQ_fract, cisQ_nat_mul, ← ha, map_pow, hσ, ← pow_mul, ← pow_mul, mul_comm]

/-- The same automorphism realizes multiplication by u at every divisor of N. -/
theorem exists_gammaGal_mul {N u : ℕ} (hN : 0 < N) (hu : Nat.Coprime u N) :
    ∃ σ : GammaGal, ∀ x : ℚ, x.den ∣ N → cycFrac σ x = Int.fract (u * x) := by
  let : NeZero N := ⟨hN.ne'⟩
  let z := cisQ (1 / N)
  have hz : IsPrimitiveRoot z N := cisQ_primitive N
  have hconj : IsConjRoot ℚ (z ^ u) z := by
    exact (Polynomial.cyclotomic_eq_minpoly_rat (hz.pow_of_coprime u hu) hN).symm.trans
      (Polynomial.cyclotomic_eq_minpoly_rat hz hN)
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  exact ⟨σ, cycFrac_eq_mul_of_pow hN σ hσ⟩

/-- Conversely every automorphism has a unit exponent, simultaneously for
all arguments of denominator dividing N. -/
theorem exists_unit_mul_gammaGal {N : ℕ} (hN : 0 < N) (σ : GammaGal) :
    ∃ u : {u : ℕ // Nat.Coprime u N}, u.val < N ∧ ∀ x : ℚ, x.den ∣ N →
      cycFrac σ x = Int.fract ((u.val : ℚ) * x) := by
  let : NeZero N := ⟨hN.ne'⟩
  have hz := cisQ_primitive N
  have hp := hz.map_of_injective σ.injective
  obtain ⟨u, hlt, hu⟩ := hz.eq_pow_of_pow_eq_one hp.pow_eq_one
  refine ⟨⟨u, (hz.pow_iff_coprime hN u).mp ?_⟩, hlt, cycFrac_eq_mul_of_pow hN σ hu.symm⟩
  rw [hu]
  exact hp

def gammaPullback {X Y : Type} (e : Y → X) : (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun v y := v (e y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluate on one chosen lift of each coprime exponent to the Galois group. -/
def gammaEval (n : ℕ) (hn : 0 < n) :
    (GammaGal → ℚ) →ₗ[ℚ] ({u : ℕ // Nat.Coprime u n} → ℚ) :=
  gammaPullback (fun u => (exists_gammaGal_mul hn u.property).choose)

theorem gammaEval_centered (n : ℕ) (hn : 0 < n) (x : ℚ) (hx : x.den ∣ n) :
    gammaEval n hn (fun g => cycFrac g x - 1 / 2) =
      fun u => Int.fract ((u.val : ℚ) * x) - 1 / 2 := by
  funext u
  exact congrArg (fun y : ℚ => y - 1 / 2)
    ((exists_gammaGal_mul hn u.property).choose_spec x hx)

/-- Pull rows back to the Galois group. Inverse to gammaEval on the span
of the centered columns at this modulus. -/
def gammaLift (n : ℕ) (hn : 0 < n) :
    ({u : ℕ // Nat.Coprime u n} → ℚ) →ₗ[ℚ] (GammaGal → ℚ) :=
  gammaPullback (fun g => (exists_unit_mul_gammaGal hn g).choose)

theorem gammaLift_centered (n : ℕ) (hn : 0 < n) (x : ℚ) (hx : x.den ∣ n) :
    gammaLift n hn (fun u => Int.fract ((u.val : ℚ) * x) - 1 / 2) =
      fun g => cycFrac g x - 1 / 2 := by
  funext g
  exact congrArg (fun y : ℚ => y - 1 / 2)
    ((exists_unit_mul_gammaGal hn g).choose_spec.2 x hx).symm

private theorem centered_li_iff_on_representatives (x : ι → ℚ) {N : ℕ} (hN : 0 < N)
    (hd : ∀ i, (x i).den ∣ N) {U : Type} (e : U → ℕ)
    (he : ∀ u, Nat.Coprime (e u) N)
    (hcover : ∀ a : ℕ, Nat.Coprime a N → a < N → ∃ u, e u = a) :
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) ↔
    LinearIndependent ℚ (fun (i : ι) (u : U) =>
      Int.fract ((e u : ℚ) * x i) - 1 / 2) := by
  constructor
  · intro h
    have realizes (g : GammaGal) : ∃ u : U, ∀ i,
        cycFrac g (x i) = Int.fract ((e u : ℚ) * x i) := by
      obtain ⟨a, hlt, ha⟩ := exists_unit_mul_gammaGal hN g
      obtain ⟨u, heq⟩ := hcover a.val a.property hlt
      exact ⟨u, fun i => by rw [heq]; exact ha (x i) (hd i)⟩
    choose u hu using realizes
    apply LinearIndependent.of_comp (gammaPullback u)
    change LinearIndependent ℚ (fun (i : ι) (g : GammaGal) =>
      Int.fract ((e (u g) : ℚ) * x i) - 1 / 2)
    simpa only [hu] using h
  · intro h
    choose σ hσ using fun u : U => exists_gammaGal_mul hN (he u)
    apply LinearIndependent.of_comp (gammaPullback σ)
    change LinearIndependent ℚ (fun (i : ι) (u : U) => cycFrac (σ u) (x i) - 1 / 2)
    simpa only [show ∀ u i, cycFrac (σ u) (x i) = Int.fract ((e u : ℚ) * x i)
      from fun u i => hσ u (x i) (hd i)] using h

/-- Any positive common denominator gives exactly the same independence test. -/
theorem centered_li_iff_weights (x : ι → ℚ) {N : ℕ} (hN : 0 < N)
    (hd : ∀ i, (x i).den ∣ N) :
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) ↔
    LinearIndependent ℚ (fun (i : ι) (u : {u : ℕ // Nat.Coprime u N}) =>
      Int.fract ((u.val : ℚ) * x i) - 1 / 2) :=
  centered_li_iff_on_representatives x hN hd
    (fun u : {u : ℕ // Nat.Coprime u N} => u.val) (fun u => u.property)
    (fun a ha _ => ⟨⟨a, ha⟩, rfl⟩)

/-- The same test with precisely one row per invertible residue class. -/
theorem centered_li_iff_zmod_weights (x : ι → ℚ) {N : ℕ} (hN : 0 < N)
    (hd : ∀ i, (x i).den ∣ N) :
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) ↔
    LinearIndependent ℚ (fun (i : ι) (u : (ZMod N)ˣ) =>
      Int.fract (((u : ZMod N).val : ℚ) * x i) - 1 / 2) := by
  let : NeZero N := ⟨hN.ne'⟩
  apply centered_li_iff_on_representatives x hN hd
    (fun u : (ZMod N)ˣ => (u : ZMod N).val) ZMod.val_coe_unit_coprime
  intro a ha hlt
  refine ⟨ZMod.unitOfCoprime a ha, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Finite restrictions may use different common denominators. -/
theorem centered_li_iff_finite_weights (x : ι → ℚ) :
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) ↔
    ∀ s : Finset ι, ∃ N : ℕ, 0 < N ∧ (∀ i : ↥s, (x i).den ∣ N) ∧
      LinearIndependent ℚ (fun (i : ↥s) (u : {u : ℕ // Nat.Coprime u N}) =>
        Int.fract ((u.val : ℚ) * x i) - 1 / 2) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  constructor
  · intro h s
    let N := ∏ i ∈ s, (x i).den
    have hN : 0 < N := Finset.prod_pos (fun i _ => (x i).den_pos)
    have hd : ∀ i : ↥s, (x i).den ∣ N := fun i =>
      Finset.dvd_prod_of_mem (fun j => (x j).den) i.property
    exact ⟨N, hN, hd, (centered_li_iff_weights (fun i : ↥s => x i) hN hd).mp (h s)⟩
  · intro h s
    obtain ⟨N, hN, hd, h⟩ := h s
    exact (centered_li_iff_weights (fun i : ↥s => x i) hN hd).mpr h

theorem centered_li_of_finite_weights (x : ι → ℚ)
    (hw : ∀ s : Finset ι, ∃ N : ℕ, 0 < N ∧ (∀ i : ↥s, (x i).den ∣ N) ∧
      LinearIndependent ℚ (fun (i : ↥s) (u : {u : ℕ // Nat.Coprime u N}) =>
        Int.fract ((u.val : ℚ) * x i) - 1 / 2)) :
    LinearIndependent ℚ (fun (i : ι) (g : GammaGal) => cycFrac g (x i) - 1 / 2) :=
  (centered_li_iff_finite_weights x).mpr hw

end FourRows
