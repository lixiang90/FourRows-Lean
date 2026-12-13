module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Data
public import OAI.NumberTheory.Transcendence.Exponential.Monomial
public import OAI.NumberTheory.Transcendence.Exponential.Fields.EPSpec
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
import OAI.NumberTheory.Transcendence.Exponential.Fields.Gamma
import OAI.NumberTheory.Transcendence.Fields.Core
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Semipure
import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtExp
import OAI.NumberTheory.Transcendence.MixedTate.AV.RAPI
import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
import OAI.NumberTheory.Transcendence.MixedTate.OneKummer
import OAI.NumberTheory.Transcendence.Proofs.CommonPeriodFields
import OAI.NumberTheory.Transcendence.Proofs.ExponentialIndependence
import OAI.NumberTheory.Transcendence.Proofs.PeriodsAndApproximation
import OAI.NumberTheory.Transcendence.Shared.TatePi

/-! CM eigenperiods in two period fields.

Use the same universal vector extension as the eigenperiod. In a frame for
that extension the comparison matrix recovers every rational cycle. An
algebraic linear form on this cycle therefore gives an element of both
period fields. Passing to the rational span of multiplicative classes
gives algebraicity of every nonintegral rational Gamma value.
-/

namespace FourRows

open Matrix AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Exponential
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.MumfordTate

/-- Intersection of the pure geometric and 1-motivic period fields. -/
@[expose] public noncomputable def pureOneField : IntermediateField qbar ℂ :=
  (HGeometric.purePart id).periodField ⊓ MixedTate.F1

private theorem entry_mem {n : Type} [DecidableEq n] [Fintype n] {X : HSys n}
    {w : ℤ} (h : MixedTate.IsOneMotivic X) (hw : X.PureWeight id w) (i j : n) :
    X.P i j ∈ pureOneField := by
  let : MixedTate.GeometricGeneric := MixedTate.GeometricGeneric.assembled
  have hg : HGeometric X := MixedTate.OneGeometric.assembled _ _ _ _ h
  have hs : X.Semipure id :=
    (MixedTate.geometric_generic.exhausts hg).semipure_iff.mpr hw.isHom_diagTwo
  exact ⟨RSys.Pred.mem_periodField (p := HGeometric.purePart id) (X := X) ⟨hg, hs⟩ i j,
    RSys.Pred.mem_periodField (p := @MixedTate.IsOneMotivic) h i j⟩

private theorem tate_mem : tatePeriod ∈ pureOneField := by
  let : MixedTate.OneKummerTheory := MixedTate.OneKummerTheory.assembled
  exact entry_mem MixedTate.isOneMotivic_tate hTate_tateAction.pureWeight () ()

public theorem pi_pureOne : (Real.pi : ℂ) ∈ pureOneField :=
  (tatePeriod_mem_iff_pi pureOneField).mp tate_mem

public theorem pi_pure : (Real.pi : ℂ) ∈ (HGeometric.purePart id).periodField :=
  pi_pureOne.1

public theorem pi_F1 : (Real.pi : ℂ) ∈ MixedTate.F1 :=
  pi_pureOne.2

private theorem coordinates {A : AGp (Sp qbar)} {n : Type} [DecidableEq n] [Fintype n]
    {X : HSys n} {f : A.Frame n} (h : f.Model X)
    (v : f.E.total.latticeQ AGp.qbarPt) :
    ∃ z : n → ℚ, f.dr (X.P.val *ᵥ fun j => (z j : ℂ)) = v.val := by
  let : AGp.ExpTheory := AGp.ExpTheory.assembled
  obtain ⟨z, hz⟩ := f.mark.rat.surjective (f.E.p.dQ AGp.qbarPt v)
  let w : f.E.total.latticeQ AGp.qbarPt := ⟨_, h.mem z⟩
  have he : f.E.p.dQ AGp.qbarPt w = f.E.p.dQ AGp.qbarPt v := by
    rw [← hz]
    apply Subtype.ext
    exact (h.proj (fun j => (z j : ℂ))).trans (f.mark.period_rat z)
  exact ⟨z, congrArg Subtype.val ((f.E.bijective_dQ AGp.qbarPt).injective he)⟩

private theorem eval_mem {n : Type} {V : Type*} [Fintype n] [AddCommGroup V] [Module ℂ V]
    (B : Module.Basis n ℂ V) (ω : V →ₗ[ℂ] ℂ) (hω : ∀ i, ω (B i) ∈ qbar)
    (P : Matrix n n ℂ) (hP : ∀ i j, P i j ∈ pureOneField) (z : n → ℚ) :
    ω (B.equivFun.symm (P *ᵥ fun j => (z j : ℂ))) ∈ pureOneField := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  apply pureOneField.sum_mem
  intro i _
  rw [map_smul, smul_eq_mul]
  refine pureOneField.mul_mem ?_ (pureOneField.algebraMap_mem ⟨_, hω i⟩)
  change (∑ j, P i j * (z j : ℂ)) ∈ pureOneField
  exact pureOneField.sum_mem fun j _ =>
    pureOneField.mul_mem (hP i j) (SubfieldClass.ratCast_mem pureOneField (z j))

/-- A CM eigenperiod is the evaluation of an algebraic linear form
on a rational cycle in a pure abelian realization. -/
public theorem eigenperiod_mem {p : ℂ} (hp : IsEigenperiod p) : p ∈ pureOneField := by
  let : RealizationTheory := RealizationTheory.assembled
  obtain ⟨E, _, _, _, D, x, _, U, hU, ω, hω, _, v, hv, rfl⟩ := hp
  obtain ⟨g⟩ := D.av.exists_frame (n := Fin (2 * D.A.dim)) (Fintype.card_fin _)
  obtain ⟨b⟩ := D.av.realizationGood.complete g.mark hU
  let f : D.A.Frame (Fin (2 * D.A.dim)) := ⟨D.av, U, hU, g.mark, b⟩
  obtain ⟨X, hX⟩ := f.exists_model.exists
  obtain ⟨z, hz⟩ := coordinates hX ⟨v, hv⟩
  have hP := entry_mem hX.realizes.isOneMotivic hX.realizes.pureWeight
  have hB : ∀ i, ω (AGp.extendBasis AGp.qbarPt b i) ∈ qbar := by
    intro i
    rw [AGp.extendBasis_apply]
    exact hω (b i)
  change f.dr (X.P.val *ᵥ fun j => (z j : ℂ)) = v at hz
  rw [← hz]
  exact eval_mem (AGp.extendBasis AGp.qbarPt b) ω hB X.P.val hP z

/-- Clearing rational exponents in complex multiplicative classes puts
a positive power in the original coefficient field. -/
public theorem power_mem_of_mclass {K : IntermediateField qbar ℂ}
    {s : Set ℂ} (hs : s ⊆ (K : Set ℂ)) {z : ℂ}
    (hz : z ≠ 0) (h : mclass z ∈ Submodule.span ℚ (mclass '' s)) :
    ∃ n : ℕ, 0 < n ∧ z ^ n ∈ K := by
  let H : Subgroup ℂˣ :=
    { carrier := {u | (u : ℂ) ∈ K}
      one_mem' := K.one_mem
      mul_mem' := fun hx hy => K.mul_mem hx hy
      inv_mem' := by
        intro u hu
        change (↑(u⁻¹) : ℂ) ∈ K
        rw [Units.val_inv_eq_inv_val]
        exact K.inv_mem hu }
  have hle : MClass.generated s ≤ H :=
    sup_le (fun u hu => K.algebraMap_mem ⟨u, (MClass.mem_algebraicUnits u).mp hu⟩)
      ((Subgroup.closure_le _).mpr (fun _ hu => hs hu))
  obtain ⟨n, hn, hn'⟩ := (MClass.mem_span_iff_pow_mem (u := Units.mk0 z hz)).mp h
  refine ⟨n, hn, ?_⟩
  have hm : (↑((Units.mk0 z hz) ^ n) : ℂ) ∈ K := hle hn'
  rw [Units.val_pow_eq_pow_val] at hm
  exact hm

/-- This includes a power for each nonintegral rational Gamma value. -/
public theorem cm_power_mem {z : ℂ} (hz : z ∈ EP.C) :
    ∃ n : ℕ, 0 < n ∧ z ^ n ∈ pureOneField := by
  refine power_mem_of_mclass (s := insert tatePeriod {p | IsEigenperiod p}) ?_ hz.1 hz.2
  intro p hp
  rcases hp with rfl | hp
  · exact tate_mem
  · exact eigenperiod_mem hp

public theorem gamma_power_mem (x : ℚ) (hx : Int.fract x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ Complex.Gamma x ^ n ∈ pureOneField :=
  cm_power_mem (EP.GammaLabels.assembled.gamma x (rat_noninteger_iff.mpr hx)).1

/-- Rational span of CM period classes is algebraic over the intersection. -/
public theorem cm_pureOne : cmSpace ≤ mAlg pureOneField := by
  have of_mem (p : ℂ) (hp : p ∈ pureOneField) : mclass p ∈ mAlg pureOneField :=
    mclass_mem_alg.mpr (isAlgebraic_algebraMap (A := ℂ) (⟨p, hp⟩ : pureOneField))
  exact cmSpace_le (of_mem _ tate_mem) fun p hp => of_mem p (eigenperiod_mem hp)

public theorem gamma_pureOne (x : ℚ) (hx : Int.fract x ≠ 0) :
    IsAlgebraic pureOneField (Complex.Gamma x) :=
  mclass_mem_alg.mp (cm_pureOne
    (EP.GammaLabels.assembled.gamma x (rat_noninteger_iff.mpr hx)).1.2)

public theorem gamma_pure (x : ℚ) (hx : Int.fract x ≠ 0) :
    IsAlgebraic (HGeometric.purePart id).periodField (Complex.Gamma x) :=
  (gamma_pureOne x hx).mono_base inf_le_left

public theorem gamma_F1 (x : ℚ) (hx : Int.fract x ≠ 0) :
    IsAlgebraic MixedTate.F1 (Complex.Gamma x) :=
  (gamma_pureOne x hx).mono_base inf_le_right

end FourRows
