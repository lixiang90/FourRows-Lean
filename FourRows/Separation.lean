import FourRows.Coordinates
import FourRows.Words

noncomputable section
namespace FourRows.CRT

variable {d : ℕ} [NeZero d] {a b : GroupAt d} {c : ℕ → ℕ}

omit [NeZero d] in
theorem box_at_self (ha : Word a) (hc : holes a c) : box a c a = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  have hne : coord p a ≠ c p := fun h => (hc p hp).out (h ▸ ha.1 p hp)
  simp [factor,hne]

theorem box_at_reflection (ha : Word a) (hc : holes a c) :
    box a c (-a) = 0 ∨ box a c (-a) = -1 := by
  rcases ha.2 with ⟨p,hp,hpos,_⟩ | ⟨hodd,hall⟩
  · left
    have hn : coord p (-a) ≠ coord p a := by
      rw [coord_neg hp]
      intro he
      exact pos_not_neg (prime_coord hp) (coord_lt p a) hpos (by rw [he]; exact hpos)
    have hn' : coord p (-a) ≠ c p := by
      intro he
      have he' : ordProj[p] d - c p = coord p a := by
        rw [← he, coord_neg hp, Nat.sub_sub_self (coord_lt p a).le]
      have hs := (hc p hp).opp (he'.symm ▸ ha.1 p hp)
      rw [he'] at hs
      exact single_not_pos hs hpos
    exact Finset.prod_eq_zero hp (by simp [factor,hn,hn'])
  · right
    have hw (p : ℕ) (hp : p ∈ d.primeFactors) : factor a c (-a) p = -1 := by
      have he : coord p (-a) = c p := (coord_neg hp a).trans ((hc p hp).fixed (hall p hp)).symm
      have hn : c p ≠ coord p a := fun h => (hc p hp).out (h.symm ▸ ha.1 p hp)
      simp [factor,he,hn]
    rw [box, Finset.prod_eq_pow_card hw, hodd.neg_one_pow]

def oddBox (a : GroupAt d) (c : ℕ → ℕ) (u : GroupAt d) :=
  box a c u - box a c (-u)

theorem oddBox_self (ha : Word a) (hc : holes a c) : oddBox a c a ≠ 0 := by
  rcases box_at_reflection ha hc with h|h <;> norm_num [oddBox,box_at_self ha hc,h]

omit [NeZero d] in
theorem oddBox_odd (a : GroupAt d) (c : ℕ → ℕ) (u : GroupAt d) :
    oddBox a c (-u) = -oddBox a c u := by simp [oddBox]

theorem oddBox_sum (hc : holes a c) (p : ℕ) (hp : p ∈ d.primeFactors)
    (g : GroupAt (d/p) → ℂ) :
    ∑ u, oddBox a c u * g (ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)) u) = 0 := by
  let red := ZMod.unitsMap (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have he (u : GroupAt d) : red (-u) = -red u := by
    apply Units.ext
    exact map_neg (ZMod.castHom (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
      (ZMod (d/p))) (u : ZMod d)
  have hz := box_sum a c p hp (hc p hp).lt (hc p hp).cop (hc p hp).eq
  change ∑ u, oddBox a c u * g (red u) = 0
  have h0 : ∑ u, box a c u * g (red u) = 0 := hz g
  simp only [oddBox, sub_mul, Finset.sum_sub_distrib, h0, zero_sub, neg_eq_zero]
  refine Eq.trans ?_ (hz (fun v => g (-v)))
  apply Fintype.sum_equiv (Equiv.neg _)
  intro u
  change box a c (-u) * g (red u) = box a c (-u) * g (-red (-u))
  rw [he,neg_neg]

theorem box_unique (hb : Word b) (hc : holes a c) (h : box a c b ≠ 0) : b = a := by
  apply coord_injective
  intro p hp
  exact (box_support h p hp).resolve_right (fun he => (hc p hp).out (he ▸ hb.1 p hp))

theorem reflection_triangular (ha : Word a) (hb : Word b) (hc : holes a c)
    (hle : (singles b).card ≤ (singles a).card) (h : box a c (-b) ≠ 0) : b = a := by
  have other (p : ℕ) (hp : p ∈ d.primeFactors) (he : coord p (-b) = c p) :
      single p (ordProj[p] d) (coord p b) := by
    have e : ordProj[p] d - c p = coord p b := by
      rw [← he, coord_neg hp, Nat.sub_sub_self (coord_lt p b).le]
    rw [← e]
    apply (hc p hp).opp
    rw [e]
    exact hb.1 p hp
  have sub : singles a ⊆ singles b := by
    intro p hm
    obtain ⟨hp,hs⟩ := mem_singles.mp hm
    apply mem_singles.mpr
    refine ⟨hp, ?_⟩
    rcases box_support h p hp with he|he
    · have hh : c p = coord p b := by
        rw [(hc p hp).fixed hs, ← he, coord_neg hp, Nat.sub_sub_self (coord_lt p b).le]
      exact ((hc p hp).out (hh.symm ▸ hb.1 p hp)).elim
    exact other p hp he
  have equal := Finset.eq_of_subset_of_card_le sub hle
  have same (p : ℕ) (hp : p ∈ d.primeFactors) :
      single p (ordProj[p] d) (coord p a) ↔ single p (ordProj[p] d) (coord p b) := by
    simpa only [mem_singles, hp, true_and] using
      (show p ∈ singles a ↔ p ∈ singles b by rw [equal])
  rcases ha.2 with ⟨p,hp,hpos,hl⟩|⟨_,hall⟩
  · have no : ¬ single p (ordProj[p] d) (coord p b) :=
      fun h' => single_not_pos ((same p hp).mpr h') hpos
    have he := (box_support h p hp).resolve_right (fun e => no (other p hp e))
    rw [coord_neg hp] at he
    rcases hb.2 with ⟨r,hr,hpos',hl'⟩|⟨_,hall'⟩
    · rcases lt_trichotomy p r with lt|rfl|gt
      · exact (no (hl' _ hp lt)).elim
      · have hneg : positive p (ordProj[p] d) (ordProj[p] d - coord p b) := by
          rw [he]; exact hpos
        exact (pos_not_neg (prime_coord hp) (coord_lt p b) hpos' hneg).elim
      · exact (single_not_pos ((same r hr).mp (hl _ hr gt)) hpos').elim
    exact (no (hall' _ hp)).elim
  · apply coord_injective
    intro p hp
    exact ((same _ hp).mp (hall _ hp)).2.2.trans (hall _ hp).2.2.symm

theorem isolates (ha : Word a) (hb : Word b) (hc : holes a c)
    (hle : (singles b).card ≤ (singles a).card) (hne : b ≠ a) : oddBox a c b = 0 := by
  have h1 : box a c b = 0 := Classical.byContradiction fun h => hne (box_unique hb hc h)
  have h2 : box a c (-b) = 0 := Classical.byContradiction fun h => hne (reflection_triangular ha hb hc hle h)
  rw [oddBox, h1, h2, sub_zero]

end FourRows.CRT
end
