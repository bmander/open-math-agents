import research.Erdos556.ThreeBlockPartition

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- An exclusive cut puts all but 2d of its vertices into one component,
even when all exceptional ordered pairs are concentrated in a few rows. -/
theorem component_of_exclusive_cut {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) [∀ i, DecidableRel (R i).Adj] (i : Fin 3)
    (X Y : Finset I) (ds : Disjoint X Y) (he : exclusive R i X Y) (E : Finset (I × I)) {d : ℕ}
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (R j).Adj x y)
    (err : E.card < (d+1)*(d+1)) (hx : d < X.card) (hy : 2*d < Y.card) :
    ∃ r, X.card + Y.card ≤ (component (R i) r).card + 2*d := by
  classical
  let G := R i
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : G.Adj x y := by
    obtain ⟨j,h⟩ := cover x y (ds.forall_ne_finset hx hy) hxy
    change (R i).Adj x y
    exact he x hx y hy j h ▸ h
  have loss := (cut_deficit G X Y E cross).trans_lt err
  let S := X.filter fun x => (Y.filter fun y => ¬G.Adj x y).card ≤ d
  have hS : X.card-d ≤ S.card := many_good G X Y (Nat.sub_le ..)
    (loss.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ X.card-(X.card-d)+1)))
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < S.card)
  let N := Y.filter (G.Adj r)
  have row (u) (hu : u ∈ S) := (mem_filter.mp hu).2
  have hdeg := card_filter_add_card_filter_not (s := Y) (G.Adj r)
  have hrdeg := row r hr
  have conn : S ∪ N ⊆ component G r := by
    intro v hv
    apply (mem_component G r v).mpr
    rcases mem_union.mp hv with hs | hn
    · obtain ⟨y,_,hry,hvy⟩ := common_neighbor G Y hy (row r hr) (row v hs)
      exact hry.reachable.trans hvy.symm.reachable
    · exact (mem_filter.mp hn).2.reachable
  have dis : Disjoint S N := ds.mono (filter_subset ..) (filter_subset ..)
  have le := card_le_card conn
  rw [card_union_of_disjoint dis] at le
  change N.card + _ = Y.card at hdeg
  exact ⟨r,by change X.card + Y.card ≤ (component G r).card + 2*d; omega⟩

/-- GRSS small-fourth-class case. Here 4Q ≤ t ≤ 4Q+3, k is the matching
threshold, d bounds the defects after trimming, and at most 12e clusters
are outside the three principal classes. The conclusion gives an actual
total EC2 partition. All its errors tend to zero with e/Q and τ. -/
theorem small_fourth_class {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e k d : ℕ) (σ : Equiv.Perm (Fin 3)) (X Y Z : Finset I)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (err : E.card < (d+1)*(d+1))
    (pY : exclusive (palette c p η τ) (σ 1) X Y) (pZ : exclusive (palette c p η τ) (σ 2) X Z)
    (internal : InternalBound (palette c p η τ) k d) (noCut : ¬OversizedCut (palette c p η τ) k d)
    (cap : ∀ i u, (component (palette c p η τ i) u).card + Q ≤ Fintype.card I)
    (widthY : 2*d < Y.card) (widthZ : 2*d < Z.card) (largestY : Y.card ≤ X.card) (largestZ : Z.card ≤ X.card)
    (few : (univ \ (X ∪ Y ∪ Z)).card ≤ 12*e)
    (ht : 4*Q ≤ Fintype.card I) (ht' : Fintype.card I ≤ 4*Q+3)
    (he : 0 < e) (small : 100*e ≤ Q) (hd : d ≤ e) (hk : Q ≤ k) (hk' : k ≤ Q+e) :
    ∃ g : I → Fin 4,
      let S := fun j => univ.filter (fun x => g x = j)
      let dense := fun (i : Fin 3) (A B : Finset I) =>
        ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
          (3000*(e:ℝ)/Q+2*τ)*A.card*B.card
      (∀ j, Q-14*e ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
        dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1) := by
  classical
  let R := palette c p η τ
  have dy : Y.card < k+d := Nat.lt_of_not_ge fun h =>
    noCut ⟨σ 1,X,Y,xy,h.trans largestY,h,pY⟩
  have dz : Z.card < k+d := Nat.lt_of_not_ge fun h =>
    noCut ⟨σ 2,X,Z,xz,h.trans largestZ,h,pZ⟩
  have count := card_sdiff_add_card_eq_card (subset_univ (X ∪ Y ∪ Z))
  rw [card_univ,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨xz,yz⟩),
    card_union_of_disjoint xy] at count
  obtain ⟨r,cr⟩ := component_of_exclusive_cut R (σ 1) X Y xy pY E cover err (by omega) widthY
  obtain ⟨v,cv⟩ := component_of_exclusive_cut R (σ 2) X Z xz pZ E cover err (by omega) widthZ
  have cy : (component (R (σ 1)) r).card + Q ≤ Fintype.card I := cap _ _
  have cz : (component (R (σ 2)) v).card + Q ≤ Fintype.card I := cap _ _
  have lowerY : Q-14*e ≤ Y.card := by omega
  have lowerZ : Q-14*e ≤ Z.card := by omega
  have lowerX : 2*(Q-14*e) ≤ X.card := by omega
  let a := 16*e
  have one : Attachment R (σ 1) X Y k d a := ⟨xy,pY,by dsimp [a]; omega⟩
  have two : Attachment R (σ 2) X Z k d a := ⟨xz,pZ,by dsimp [a]; omega⟩
  have qpos : 0 < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  apply ec2_of_three_blocks c hc p hne hdis η τ _ hτ (by positivity) k d (Q-14*e) σ X Y Z yz E a a
    cover internal one two lowerX lowerY lowerZ
  have ec : E.card ≤ 4*e*Q := by
    have mult := Nat.mul_le_mul (by omega : d+1 ≤ 2*e) (by omega : d+1 ≤ 2*Q)
    nlinarith only [err.le,mult]
  have xc : X.card ≤ 5*Q := by have := card_le_univ X; omega
  have coeff : 4*(a-1)+2*d ≤ 66*e := by dsimp [a]; omega
  have iBound := Nat.mul_le_mul coeff xc
  have rest := Nat.mul_le_mul few xc
  have total : E.card + (4*(a-1)+2*d)*X.card + (4*(a-1)+2*d)*X.card +
      (univ \ (X ∪ Y ∪ Z)).card * X.card ≤ 724*e*Q := by nlinarith only [ec,iBound,rest]
  have qhalf : (Q:ℝ) ≤ 2*((Q-14*e : ℕ):ℝ) := by exact_mod_cast (by omega : Q ≤ 2*(Q-14*e))
  calc
    _ ≤ (724 : ℝ)*e*Q := by exact_mod_cast total
    _ ≤ 3000*(e:ℝ)/Q*((Q-14*e : ℕ):ℝ)*((Q-14*e : ℕ):ℝ) := by
      have sqle := mul_self_le_mul_self (by positivity : 0 ≤ (Q:ℝ)) qhalf
      field_simp
      nlinarith only [sqle, sq_nonneg (Q:ℝ)]

end Erdos556.ThreeBlock
