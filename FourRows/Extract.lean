import FourRows.Projection
import FourRows.Nonvanishing
import FourRows.Fourier

/-!
# Extracting a function at the largest denominator

Pairing to zero with pullbacks from the levels d/p leaves only primitive
characters. Oddness selects exactly the parity for which the first
Bernoulli coefficient is nonzero. The character projections therefore
extend by linear combination to the prescribed function.
-/

namespace FourRows.CRT

/-- Evaluate an odd function orthogonal to lower levels on the numerators
at denominator d, annihilating every column of smaller denominator. -/
theorem extract {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    (f : (ZMod d)ˣ → ℂ) (ho : ∀ u, f (-u) = -f u)
    (hz : ∀ (p : ℕ) (hp : p ∈ d.primeFactors) (g : (ZMod (d / p))ˣ → ℂ),
      ∑ u, f u * g (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) u) = 0) :
    ∃ L : (U d.factorial → ℚ) →ₗ[ℚ] ℂ, ∀ i : Point,
      (i.d < d → L (weight d.factorial i) = 0) ∧
      (∀ u : (ZMod d)ˣ, i.d = d → (u : ZMod d) = (i.a : ZMod d) →
        L (weight d.factorial i) = f u) := by
  have hf := mem_span_primitive_odd f ho hz
  clear ho hz
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨χ, rfl⟩ := hf
    obtain ⟨L, hL⟩ := exists_projection_direct hd χ.val χ.property.1 χ.property.2
      (fun _ hp ho => primitive_odd_sum_ne_zero hp ho)
    refine ⟨L, fun i => ⟨fun hi => ?_, fun u hi hu => ?_⟩⟩
    · rw [hL i hi.le, ite_eq_right hi.ne]
    · rw [hL i hi.le, ite_eq_left hi, ← hu]
  | zero =>
    exact ⟨0, fun _ => ⟨fun _ => rfl, fun _ _ _ => rfl⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨L, hL⟩ := hf
    obtain ⟨M, hM⟩ := hg
    refine ⟨L + M, fun i => ⟨fun hi => ?_, fun u hi hu => ?_⟩⟩
    · rw [LinearMap.add_apply, (hL i).1 hi, (hM i).1 hi, add_zero]
    · rw [LinearMap.add_apply, (hL i).2 u hi hu, (hM i).2 u hi hu, Pi.add_apply]
  | smul c f _ hf =>
    obtain ⟨L, hL⟩ := hf
    refine ⟨c • L, fun i => ⟨fun hi => ?_, fun u hi hu => ?_⟩⟩
    · rw [LinearMap.smul_apply, (hL i).1 hi, smul_zero]
    · rw [LinearMap.smul_apply, (hL i).2 u hi hu, Pi.smul_apply]

#print axioms FourRows.CRT.extract

end FourRows.CRT
