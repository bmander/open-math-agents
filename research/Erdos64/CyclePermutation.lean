import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import research.Erdos64.TrianglePacking

/-!
# Power-of-two cycles on matched rims

Formalization by @bmander. A cycle permutation graph consists of two disjoint
cycles of length m joined by a perfect matching. For m ≥ 4 it is triangle-free
and cubic. The positive results below only require this configuration as a
subgraph. For the standard terminology see
https://doi.org/10.1016/0095-8956(84)90068-6 .

For even m the residues σ(i)-i cannot all differ: their sum is zero, whereas
the sum of all residues modulo m is m/2. A repeated residue gives two equally
spaced matching edges. Complementary rim arcs and these two edges form an
(m+2)-cycle. Consecutive displacements instead give an (m+1)-cycle.
Constant-step matchings force a four- or eight-cycle at every rim length.
The 36-per-rim arithmetic example explains the limitation of using two matching
edges: all dyadic lengths can be missed by such cycles.
-/

section
open SimpleGraph Finset Fin.NatCast
open Erdos64.TriangleQuotient (advance cycle_adj_any)
namespace Erdos64.PermutationCycles
universe u

/-- For even m, the sum of all residues modulo m is the nonzero residue m/2. -/
theorem sum_residues {m : ℕ} [NeZero m] (even : Even m) :
    (∑ i : Fin m, i).val=m/2 := by
  obtain ⟨t,ht⟩ := even
  have tm : m=2*t := by omega
  have pos := NeZero.pos m
  have series : (∑ i ∈ range m, i)=(t-1)*m+t := by
    have h := sum_range_id_mul_two m
    obtain ⟨j,rfl⟩ : ∃ j, t=j+1 := ⟨t-1,by omega⟩
    rw [tm] at h ⊢
    have minus : 2*(j+1)-1=2*j+1 := by omega
    rw [minus] at h
    simp only [Nat.add_sub_cancel] at *
    nlinarith
  let toFin : ℕ →+ Fin m :=
    ⟨⟨fun a => (a : Fin m),by apply Fin.ext; simp⟩,fun a b => Fin.ext (Nat.add_mod a b m)⟩
  have castSum : (∑ i : Fin m, i) = ((∑ i ∈ range m, i : ℕ) : Fin m) := by
    calc
      _ = ∑ i : Fin m, (i.val : Fin m) := by simp
      _ = ∑ i ∈ range m, (i : Fin m) := Fin.sum_univ_eq_sum_range _ _
      _ = _ := (map_sum toFin id (range m)).symm
  rw [castSum,Fin.val_natCast,series,Nat.mul_add_mod_self_right]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem equal_spacing {m : ℕ} [NeZero m] (even : Even m) (σ : Equiv.Perm (Fin m)) :
    ∃ i j : Fin m, i≠j ∧ σ j-σ i=j-i := by
  classical
  let d (i : Fin m) := σ i-i
  by_contra! no
  have inj : Function.Injective d := by
    intro i j eq
    by_contra ne
    apply no i j ne
    change σ i-i=σ j-j at eq
    calc
      σ j-σ i = (σ j-j)-(σ i-i)+(j-i) := by abel
      _ = _ := by rw [eq]; simp
  have bij : Function.Bijective d := ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have s : (∑ i : Fin m, d i)=∑ i : Fin m, i := bij.sum_comp id
  have z : (∑ i : Fin m, d i)=0 := by
    simp only [d,sum_sub_distrib]
    rw [show (∑ i, σ i)=∑ i : Fin m, i from Equiv.sum_comp σ id,sub_self]
  have h := congrArg Fin.val (z.symm.trans s)
  have pos := NeZero.pos m
  obtain ⟨t,ht⟩ := even
  rw [sum_residues ⟨t,ht⟩] at h
  simp at h
  omega

/-- Two disjoint cycles in cyclic order, with an arbitrary perfect matching
between their vertex sets. The ambient graph may have additional edges. -/
structure Matched {V : Type u} (G : SimpleGraph V) (m : ℕ) [NeZero m] where
  left : Fin m ↪ V
  right : Fin m ↪ V
  disjoint : ∀ i j, left i≠right j
  leftEdge : ∀ i, G.Adj (left i) (left (i+1))
  rightEdge : ∀ i, G.Adj (right i) (right (i+1))
  matching : Equiv.Perm (Fin m)
  cross : ∀ i, G.Adj (left i) (right (matching i))

/-- Follow an arc on each rim and use the two matching edges at its ends. -/
theorem Matched.two_spokes {V : Type u} {G : SimpleGraph V} {m : ℕ} [NeZero m] (T : Matched G m)
    {a b : Fin m} (ne : a≠b) :
    cycleGraph ((b-a).val+(T.matching a-T.matching b).val+2) ⊑ G := by
  let d := (b-a).val
  let e := (T.matching a-T.matching b).val
  have ds : d<m := (b-a).isLt
  have es : e<m := (T.matching a-T.matching b).isLt
  have dp : 0<d := by
    by_contra! h
    exact ne (sub_eq_zero.mp (show b-a=0 from Fin.ext (by change d=0; omega))).symm
  have ep : 0<e := by
    by_contra! h
    exact ne (T.matching.injective (sub_eq_zero.mp (show T.matching a-T.matching b=0 from
      Fin.ext (by change e=0; omega))))
  let L (t : ℕ) := T.left (a+(t : Fin m))
  let R (t : ℕ) := T.right (T.matching b+(t : Fin m))
  have lstep (t : ℕ) : G.Adj (L t) (L (t+1)) := by simpa [L,add_assoc] using T.leftEdge (a+(t : Fin m))
  have rstep (t : ℕ) : G.Adj (R t) (R (t+1)) := by simpa [R,add_assoc] using T.rightEdge (T.matching b+(t : Fin m))
  have first : G.Adj (L d) (R 0) := by simpa [L,R,d] using T.cross b
  have close : G.Adj (R e) (L 0) := by simpa [L,R,e] using (T.cross a).symm
  let v (j : Fin (d+e+2)) := if j.val≤d then L j.val else R (j.val-(d+1))
  have inj : Function.Injective v := by
    intro i j h
    by_cases hi : i.val≤d <;> by_cases hj : j.val≤d <;> simp only [v,hi,hj,if_true,if_false] at h
    · have eq := congrArg Fin.val (add_left_cancel (T.left.injective h))
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i.val<m by omega),Nat.mod_eq_of_lt (show j.val<m by omega)] at eq
      exact Fin.ext eq
    · exact (T.disjoint _ _ h).elim
    · exact (T.disjoint _ _ h.symm).elim
    · have eq := congrArg Fin.val (add_left_cancel (T.right.injective h))
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i.val-(d+1)<m by omega),
        Nat.mod_eq_of_lt (show j.val-(d+1)<m by omega)] at eq
      apply Fin.ext; omega
  have step (j : Fin (d+e+2)) : G.Adj (v j) (v (j+1)) := by
    by_cases last : j.val=d+e+1
    · have zero : (j+1).val=0 := by rw [advance]; simp [last]
      simpa [v,last,zero,show ¬d+e+1≤d by omega,show d+e+1-(d+1)=e by omega] using close
    have next : (j+1).val=j.val+1 := by rw [advance]; simp [show j.val+1<d+e+2 by omega]
    by_cases before : j.val<d
    · simpa [v,next,before.le,show j.val+1≤d by omega] using lstep j.val
    by_cases atEnd : j.val=d
    · simpa [v,next,atEnd] using first
    · simpa [v,next,show ¬j.val≤d by omega,show ¬j.val+1≤d by omega,
        show j.val+1-(d+1)=(j.val-(d+1))+1 by omega] using rstep (j.val-(d+1))
  refine ⟨⟨⟨v,?_⟩,inj⟩⟩
  intro i j edge
  rcases cycleGraph_adj.mp edge with h|h
  · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    exact eq ▸ (step j).symm
  · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    exact eq ▸ step i

private theorem reverse_arc {m : ℕ} [NeZero m] {a b : Fin m} (ne : a≠b) :
    (a-b).val+(b-a).val=m := by
  have z : a-b=-(b-a) := by abel
  have nonzero : b-a≠0 := fun h => ne (sub_eq_zero.mp h).symm
  rw [z,Fin.val_neg,if_neg nonzero]
  omega

theorem Matched.long_cycle {V : Type u} {G : SimpleGraph V} {m : ℕ} [NeZero m] (T : Matched G m)
    (_hm : 3≤m) (even : Even m) : cycleGraph (m+2) ⊑ G := by
  obtain ⟨a,b,ne,eq⟩ := equal_spacing even T.matching
  have rev := reverse_arc (fun h => ne (T.matching.injective h))
  rw [eq] at rev
  have len : (b-a).val+(T.matching a-T.matching b).val=m := by omega
  rw [←show (b-a).val+(T.matching a-T.matching b).val+2=m+2 by omega]
  exact T.two_spokes ne

/-- The exact Erdős–Gyárfás conclusion for cycle permutation graphs whose
rim length is two below a power of two, for every choice of matching. -/
theorem Matched.power_cycle {V : Type u} {G : SimpleGraph V} {m k : ℕ} [NeZero m] (T : Matched G m)
    (hm : 3≤m) (size : m+2=2^k) : Erdos64.EdgeContraction.HasDyadic G := by
  have hk : 2≤k := by
    by_contra! h
    have cases : k=0 ∨ k=1 := by omega
    rcases cases with rfl|rfl
    · simp at size
    · simp at size
      omega
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  have q : 0<2^r := Nat.pow_pos (by decide)
  have even : Even m := by
    refine ⟨2^r-1,?_⟩
    rw [pow_succ] at size
    omega
  obtain ⟨v,p,cycle,len⟩ := (cycleGraph_isContained_iff (by omega : 3≤m+2)).mp (T.long_cycle hm even)
  exact ⟨r+1,v,p,hk,cycle,len.trans size⟩

/-- The matching displacement at i is the cyclic label difference σ(i)-i.
More than half of the labels as displacements force two consecutive ones. -/
def Matched.displacements {V : Type u} {G : SimpleGraph V} {m : ℕ} [NeZero m] (T : Matched G m) :
    Finset (Fin m) := univ.image (fun i => T.matching i-i)

theorem Matched.cycle_one_above {V : Type u} {G : SimpleGraph V} {m : ℕ} [NeZero m] (T : Matched G m)
    (hm : 3≤m) (many : m<2*T.displacements.card) : cycleGraph (m+1) ⊑ G := by
  let S := T.displacements
  let shift : Fin m ↪ Fin m := ⟨fun x => x+1,fun _ _ e => add_right_cancel e⟩
  have meet : ¬Disjoint S (S.map shift) := by
    intro dis
    have bound := Finset.card_le_univ (S ∪ S.map shift)
    rw [card_union_of_disjoint dis,card_map,Fintype.card_fin] at bound
    change m<2*S.card at many
    omega
  obtain ⟨y,hy,shifted⟩ := Finset.not_disjoint_iff.mp meet
  obtain ⟨x,hx,xy⟩ := mem_map.mp shifted
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  obtain ⟨b,_,hb⟩ := mem_image.mp hy
  change x+1=y at xy
  have h : (T.matching a-a)+1 = T.matching b-b := by rw [ha,hb,xy]
  have nonzero : (1 : Fin m)≠0 := by
    intro e
    have v : 1%m=0 := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt (by omega)] at v
    contradiction
  have ne : a≠b := by
    rintro rfl
    exact nonzero (add_left_cancel (show (T.matching a-a)+1=(T.matching a-a)+0 by simpa using h))
  have delta : T.matching b-T.matching a=(b-a)+1 := by
    calc
      _ = (T.matching b-b)-(T.matching a-a)+(b-a) := by abel
      _ = _ := by rw [←h]; abel
  have pos : (T.matching b-T.matching a).val≠0 := fun e =>
    ne (T.matching.injective (sub_eq_zero.mp (show T.matching b-T.matching a=0 from Fin.ext e))).symm
  have units := congrArg Fin.val delta
  rw [advance] at units
  split_ifs at units with small
  · have back := reverse_arc (fun e => ne (T.matching.injective e))
    have len : (b-a).val+(T.matching a-T.matching b).val+2=m+1 := by omega
    rw [←len]; exact T.two_spokes ne
  · exact (pos units).elim

theorem Matched.power_one_above {V : Type u} {G : SimpleGraph V} {m k : ℕ} [NeZero m] (T : Matched G m)
    (hm : 3≤m) (hk : 2≤k) (size : m+1=2^k) (many : m<2*T.displacements.card) :
    Erdos64.EdgeContraction.HasDyadic G := by
  obtain ⟨v,p,cycle,len⟩ := (cycleGraph_isContained_iff (by omega : 3≤m+1)).mp (T.cycle_one_above hm many)
  exact ⟨k,v,p,hk,cycle,len.trans size⟩

end Erdos64.PermutationCycles
end

section
open SimpleGraph Finset Fin.NatCast
open Erdos64.EdgeContraction
namespace Erdos64.PermutationCycles
universe u
variable {V : Type u} {G : SimpleGraph V} {m : ℕ} [NeZero m]

/-- Four matching edges at the corners of two parallel rim edges give an
eight-cycle. This also works when the labels are not globally affine. -/
theorem Matched.parallel_eight (T : Matched G m) {i j : Fin m}
    (ij : i≠j) (diagonal₁ : i+1≠j) (diagonal₂ : j+1≠i) (_hm : 3≤m)
    (link₁ : T.matching j=T.matching i+1)
    (link₂ : T.matching (j+1)=T.matching (i+1)+1) : cycleGraph 8 ⊑ G := by
  have different (x : Fin m) : x≠x+1 := fun h => (T.leftEdge x).ne (congrArg T.left h)
  let labels : Fin 8 → V := ![T.left i,T.left (i+1),T.right (T.matching (i+1)),
    T.right (T.matching (j+1)),T.left (j+1),T.left j,T.right (T.matching j),T.right (T.matching i)]
  have ne : i+1≠j+1 := fun e => ij (add_right_cancel e)
  have sides (x y : Fin m) : T.left x ≠ T.right (T.matching y) := T.disjoint _ _
  have leftInj := T.left.injective
  have rightInj := T.right.injective
  have matchInj := T.matching.injective
  have h₁ := different i
  have h₂ := different j
  have inj : Function.Injective labels := by
    intro x y e
    fin_cases x <;> fin_cases y <;> first | rfl | (simp [labels] at e; grind)
  have step (x : Fin 8) : G.Adj (labels x) (labels (x+1)) := by
    fin_cases x
    · exact T.leftEdge i
    · exact T.cross (i+1)
    · change G.Adj (T.right (T.matching (i+1))) (T.right (T.matching (j+1)))
      rw [link₂]; exact T.rightEdge _
    · exact (T.cross (j+1)).symm
    · exact (T.leftEdge j).symm
    · exact T.cross j
    · change G.Adj (T.right (T.matching j)) (T.right (T.matching i))
      rw [link₁]; exact (T.rightEdge _).symm
    · exact (T.cross i).symm
  refine ⟨⟨⟨labels,?_⟩,inj⟩⟩
  intro a b edge
  rcases cycleGraph_adj.mp edge with h|h
  · have eq : a=b+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    exact eq ▸ (step b).symm
  · have eq : b=a+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    exact eq ▸ step a

/-- Every constant-step matching (in particular any invertible affine cyclic
matching) forces a four-cycle or an eight-cycle, at any rim length. -/
theorem Matched.constant_step (T : Matched G m) (hm : 3≤m) (s : Fin m)
    (aff : ∀ i, T.matching (i+1)=T.matching i+s) : HasDyadic G := by
  let i : Fin m := 0
  let j := T.matching.symm (T.matching i+1)
  have link : T.matching j=T.matching i+1 := T.matching.apply_symm_apply _
  have uni : T.matching (j+1)=T.matching (i+1)+1 := by rw [aff,aff,link]; abel
  have sep : i≠j := fun e => (T.rightEdge (T.matching i)).ne (congrArg T.right
    ((congrArg T.matching e).trans link))
  by_cases d₁ : i+1=j
  · exact square (T.leftEdge i) (T.cross (i+1)) (by rw [d₁,link]; exact (T.rightEdge _).symm)
      (T.cross i).symm (T.disjoint _ _) (Ne.symm (T.disjoint _ _))
  by_cases d₂ : j+1=i
  · exact square (T.leftEdge j) (T.cross (j+1)) (by rw [d₂,link]; exact T.rightEdge _)
      (T.cross j).symm (T.disjoint _ _) (Ne.symm (T.disjoint _ _))
  obtain ⟨v,p,hc,hl⟩ := (cycleGraph_isContained_iff (by decide : 3≤8)).mp
    (T.parallel_eight sep d₁ d₂ hm link uni)
  exact ⟨3,v,p,by decide,hc,hl⟩

end Erdos64.PermutationCycles
end

section
namespace Erdos64.PermutationCycles

/-- With 36 vertices per rim and matching i ↦ 17 i (mod 36), no cycle
using exactly two matching edges is dyadic. For forward distance d on the
first rim, the distances on the second are the residues 17d and -17d.
This test covers all powers through 64; both lengths are at most 72. -/
theorem length36_barrier (d : Fin 36) (k : ℕ) (hk : 2≤k) :
    d.val+(17*d).val+2 ≠ 2^k ∧ d.val+(-(17*d)).val+2 ≠ 2^k := by
  by_cases less : k<7
  · have check : ∀ (i : Fin 36) (j : Fin 7), 2≤j.val →
        i.val+(17*i).val+2 ≠ 2^j.val ∧ i.val+(-(17*i)).val+2 ≠ 2^j.val := by decide
    exact check d ⟨k,less⟩ hk
  · have big : 2^7≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have a := (17*d).isLt
    have b := (-(17*d)).isLt
    change 128≤2^k at big
    omega

end Erdos64.PermutationCycles
end
