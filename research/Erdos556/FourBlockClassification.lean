import research.Erdos556.OrderedFourBlocks
import research.Erdos556.SmallFourthClass

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases Erdos556.ThreeBlock
namespace Erdos556.FourBlockSizes

def QuarterPair {I : Type*} [Fintype I] [DecidableEq I] (R : Fin 3 → SimpleGraph I)
    (Q e k d : ℕ) : Prop :=
  ∃ (F : Fin 4 → Finset I) (σ : Equiv.Perm (Fin 3)), Monotone (fun i => (F i).card) ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧ Pattern R F σ ∧
    Fintype.card I ≤ (F 3).card + (F 0).card + (F 1).card + (F 2).card + 2*d ∧
    Q-8*e ≤ (F 1).card ∧ (F 2).card ≤ Q+2*e ∧
    2*Q-6*e ≤ (F 0).card+(F 3).card ∧ (F 0).card+(F 3).card < 2*k+2*d ∧ 24*e ≤ (F 0).card

def ClusterEC2 {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (p : I → Finset V) (q : ℕ) (ε : ℝ) : Prop :=
  ∃ (g : I → Fin 4) (σ : Equiv.Perm (Fin 3)),
    let S := fun j => univ.filter (fun x => g x = j)
    let dense := fun (i : Fin 3) (A B : Finset I) =>
      ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤ ε*A.card*B.card
    (∀ j, q ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
      dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1)

/-- All possible class sizes of the original four-block dichotomy. Either a
connected matching reaches the cycle threshold, a total EC2 partition exists,
or the two middle classes are near quarters and the complementary pair has
total size near half. The last alternative includes EC1 and the unbalanced
case; it retains the colours of all six cuts. -/
theorem classify_four_blocks {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e k d : ℕ) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (err : E.card < (d+1)*(d+1)) (four : FourBlocks (palette c p η τ) d (d+d))
    (internal : InternalBound (palette c p η τ) k d) (noCut : ¬OversizedCut (palette c p η τ) k d)
    (cap : ∀ i u, (component (palette c p η τ i) u).card + Q ≤ Fintype.card I)
    (ht : 4*Q ≤ Fintype.card I) (ht' : Fintype.card I ≤ 4*Q+3) (he : 0 < e)
    (small : 300*e ≤ Q) (hd : d ≤ e) (hk : Q ≤ k) (hk' : k ≤ Q+e)
    (scale : Fintype.card I/(e+1) ≤ e) :
    let R := palette c p η τ
    (∃ (i : Fin 3) (N : (R i).Subgraph), N.IsMatching ∧ N.verts.ncard = 2*k ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v) ∨
    ClusterEC2 c p (Q-42*e) (9000*(e:ℝ)/Q+2*τ) ∨ QuarterPair R Q e k d := by
  classical
  let R := palette c p η τ
  obtain ⟨F,σ,ord,dis,cov,wide,pat⟩ := ordered_four_blocks R d (d+d) four
  let X := F 3
  let Y := fun i : Fin 3 => F i.castSucc
  have toX (i : Fin 3) : (Y i).card ≤ X.card := ord (Fin.le_last _)
  have xdis (i : Fin 3) : Disjoint X (Y i) := dis (i := 3) (j := i.castSucc) (Fin.castSucc_ne_last i).symm
  have outer : (F 1).card ≤ (F 2).card := ord (by decide : (1 : Fin 4) ≤ 2)
  have x0 := toX 0; have x1 := toX 1; have x2 := toX 2
  by_cases medium : 24*e ≤ (F 0).card
  · let R' := fun i => R (σ i)
    have cov' (x y) (ne : x ≠ y) (good : (x,y) ∉ E) : ∃ i, (R' i).Adj x y := by
      obtain ⟨j,hj⟩ := cover x y ne good
      exact ⟨σ.symm j,by simpa [R'] using hj⟩
    have pure (i : Fin 3) : exclusive R' i X (Y i) :=
      fun x hx y hy j hj => σ.injective (pat.1 i x hx y hy _ hj)
    have no' : ¬OversizedCut R' k d := by
      rintro ⟨i,A,B,ds,ha,hb,pure'⟩
      apply noCut
      refine ⟨σ i,A,B,ds,ha,hb,?_⟩
      intro x hx y hy j hj
      obtain ⟨l,rfl⟩ := σ.surjective j
      exact congrArg σ (pure' x hx y hy l hj)
    have base : 4*Q ≤ X.card+(Y 0).card+(Y 1).card+(Y 2).card+2*d := by
      change 4*Q ≤ (F 3).card+(F 0).card+(F 1).card+(F 2).card+2*d
      omega
    have sc : X.card/(e+1) ≤ e := (Nat.div_le_div_right (card_le_univ X)).trans scale
    rcases intermediate_or_two_quarters R' E cov' X Y xdis pure Q e k d err he hd hk' sc base toX
      (fun i => medium.trans (ord (Fin.zero_le i.castSucc))) no' with matchR | ⟨j,short,near⟩
    · obtain ⟨i,N,hm,sz,conn⟩ := matchR
      exact Or.inl ⟨σ i,N,hm,sz,conn⟩
    · right; right
      have upper (i) : (Y i).card < k+d := Nat.lt_of_not_ge fun le =>
        no' ⟨i,X,Y i,xdis i,le.trans (toX i),le,pure i⟩
      have short0 := (Nat.add_le_add_left (ord (Fin.zero_le j.castSucc)) X.card).trans_lt short
      have u1 := upper 1; have u2 := upper 2
      change (F 1).card < k+d at u1
      change (F 2).card < k+d at u2
      change (F 3).card+(F 0).card < 2*k+2*d at short0
      exact ⟨F,σ,ord,dis,pat,by omega,by omega,by omega,by omega,by omega,medium⟩
  · right; left
    have ij (i j : Fin 4) (ne : i ≠ j) := dis ne
    have leftout := card_sdiff_add_card_eq_card (subset_univ (X ∪ F 1 ∪ F 2))
    rw [card_univ,card_union_of_disjoint (disjoint_union_left.mpr
      ⟨ij 3 2 (by decide),ij 1 2 (by decide)⟩),card_union_of_disjoint (ij 3 1 (by decide))] at leftout
    have few : (univ \ (X ∪ F 1 ∪ F 2)).card ≤ 12*(3*e) := by dsimp [X] at leftout ⊢; omega
    obtain ⟨g,ok⟩ := small_fourth_class c hc p hne hdis η τ hτ Q (3*e) k d σ X (F 1) (F 2)
      (xdis 1) (xdis 2) (ij 1 2 (by decide)) E cover err (pat.1 1) (pat.1 2) internal noCut cap
      wide (wide.trans_le outer) x1 x2 few ht ht' (by omega) (by omega) (by omega) hk (by omega)
    refine ⟨g,σ,?_⟩
    have lo : Q-14*(3*e) = Q-42*e := by omega
    have coeff : 3000*((3*e:ℕ):ℝ)/Q = 9000*(e:ℝ)/Q := by push_cast; ring
    simpa only [lo,coeff] using ok

end Erdos556.FourBlockSizes
