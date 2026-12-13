import FourRows.Selected
import FourRows.Extract
import FourRows.Separation

/-! A finite relation has a largest denominator. Among its nonzero terms
at this denominator take one with the largest number of single positions.
The corresponding signed product isolates that term. -/

noncomputable section
namespace FourRows.CRT

open OAI.NumberTheory.Transcendence.Exponential

def count (i : Offered) : ℕ := (singles (word_exists i.val i.property).choose).card

theorem at_level (i : Offered) {d : ℕ} (h : i.val.d = d) :
    ∃ u : GroupAt d, Word u ∧ (singles u).card = count i ∧
      ((u : ZMod d) = (i.val.a : ZMod d) ∨ (u : ZMod d) = -(i.val.a : ZMod d)) := by
  subst d
  have he := (word_exists i.val i.property).choose_spec
  exact ⟨_,he.1,rfl,he.2⟩

/-- A functional on the actual cyclotomic label space, with no bound
on the common denominator or the number of terms. -/
theorem isolate (j : Offered) :
    ∃ L : (GammaGal → ℚ) →ₗ[ℚ] ℂ, L (column j.val) ≠ 0 ∧
      ∀ i : Offered, i ≠ j →
        (i.val.d < j.val.d ∨ i.val.d = j.val.d ∧ count i ≤ count j) →
          L (column i.val) = 0 := by
  let d := j.val.d
  have hd : 3 ≤ d := j.val.den_ge
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨a, ha, ca, sa⟩ := at_level j (d := d) rfl
  obtain ⟨c, hc⟩ := choose_holes a ha.1
  obtain ⟨F, hF⟩ := extract hd (oddBox a c) (oddBox_odd a c) (oddBox_sum hc)
  let L := F.comp (gammaEval d.factorial (Nat.factorial_pos _))
  have hL (i : Point) (hi : i.d ≤ d) : L (column i) = F (weight d.factorial i) := by
    apply congrArg F
    exact gammaEval_centered _ _ i.x
      (i.den_dvd.trans (Nat.dvd_factorial (by linarith [i.den_ge]) hi))
  have he (i : Point) (hi : i.d = d) (x : GroupAt d)
      (hs : (x : ZMod d) = (i.a : ZMod d) ∨ (x : ZMod d) = -(i.a : ZMod d)) :
      L (column i) = 0 ↔ oddBox a c x = 0 := by
    rw [hL i hi.le]
    rcases hs with h|h
    · rw [(hF i).2 x hi h]
    · have hn : ((-x : GroupAt d) : ZMod d) = (i.a : ZMod d) := by
        rw [Units.val_neg,h,neg_neg]
      rw [(hF i).2 (-x) hi hn, oddBox_odd, neg_eq_zero]
  refine ⟨L, (he j.val rfl a sa).not.mpr (oddBox_self ha hc), ?_⟩
  intro i hn h
  rcases h with hlt | ⟨hi,hle⟩
  · rw [hL i.val hlt.le]
    exact (hF i.val).1 hlt
  obtain ⟨b,hb,cb,sb⟩ := at_level i (d := d) hi
  apply (he i.val hi b sb).mpr
  apply isolates ha hb hc (by rw [ca,cb]; exact hle)
  rintro rfl
  exact hn (Subtype.ext (eq_of_signed hi rfl _ sb sa))

theorem original_independent : LinearIndependent ℚ (fun i : Offered => column i.val) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s f hf i hi
  by_contra hn
  let t := s.filter (fun k => f k ≠ 0)
  obtain ⟨k,hk,mk⟩ := t.exists_max_image (fun k => k.val.d)
    ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let r := t.filter (fun l => l.val.d = k.val.d)
  obtain ⟨j,hj,mj⟩ := r.exists_max_image count ⟨k,Finset.mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨hjt,ej⟩ := Finset.mem_filter.mp hj
  obtain ⟨hjs,hnj⟩ := Finset.mem_filter.mp hjt
  obtain ⟨L,hL,hzero⟩ := isolate j
  have h := congrArg L hf
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hjs] at h
  · rw [map_smul, smul_eq_zero] at h
    exact h.elim hnj hL
  intro l hl hne
  rw [map_smul]
  by_cases hz : f l = 0
  · rw [hz, zero_smul]
  have hm : l ∈ t := Finset.mem_filter.mpr ⟨hl,hz⟩
  have hh : l.val.d ≤ j.val.d := (mk l hm).trans_eq ej.symm
  have hcond : l.val.d < j.val.d ∨ l.val.d = j.val.d ∧ count l ≤ count j := by
    rcases hh.lt_or_eq with lt|eq
    · exact Or.inl lt
    exact Or.inr ⟨eq,mj l (Finset.mem_filter.mpr ⟨hm,eq.trans ej⟩)⟩
  rw [hzero l hne hcond, smul_zero]

theorem all_pass : ∀ j : Point, offered j → passes j :=
  full_iff.mp original_independent

theorem selected_eq_offered : selected = offered := by
  funext i
  exact propext ⟨And.left, fun hi => ⟨hi,all_pass i hi⟩⟩

instance : Infinite Offered := by
  let f : Index → Offered := fun i => ⟨i.val, i.property.1⟩
  exact Infinite.of_injective f
    (fun _ _ h => Subtype.ext (congrArg (fun i : Offered => i.val) h))

#print axioms original_independent
#print axioms selected_eq_offered
end FourRows.CRT
end
