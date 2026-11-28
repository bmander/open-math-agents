import research.Erdos556.IntermediateBlocks

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.IntermediateBlocks
namespace Erdos556.FourBlockSizes

/-- If each smaller class has at least 24e clusters, the asymmetric matching
bound rules out every obstruction except a pair of nearly quarter-sized
classes. In the residual case the two complementary classes together have
fewer than 2k+2d vertices, which explicitly records the capacity obstruction. -/
theorem intermediate_or_two_quarters {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (E : Finset (V × V)) (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    (X : Finset V) (Y : Fin 3 → Finset V) (ds : ∀ i, Disjoint X (Y i))
    (pure : ∀ i, exclusive R i X (Y i)) (Q e k d : ℕ)
    (err : E.card < (d+1)*(d+1)) (he : 0 < e) (hd : d ≤ e) (hk : k ≤ Q+e)
    (scale : X.card/(e+1) ≤ e) (covered : 4*Q ≤ X.card+(Y 0).card+(Y 1).card+(Y 2).card+2*d)
    (large : ∀ i, (Y i).card ≤ X.card) (medium : ∀ i, 24*e ≤ (Y i).card)
    (noCut : ¬OversizedCut R k d) :
    (∃ (i : Fin 3) (N : (R i).Subgraph), N.IsMatching ∧ N.verts.ncard = 2*k ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v) ∨
    ∃ j : Fin 3, X.card+(Y j).card < 2*k+2*d ∧
      ∀ i ≠ j, Q-8*e ≤ (Y i).card ∧ (Y i).card ≤ Q+2*e := by
  classical
  have upper (i) : (Y i).card < k+d := Nat.lt_of_not_ge fun le =>
    noCut ⟨i,X,Y i,ds i,le.trans (large i),le,pure i⟩
  by_cases room : ∀ i, 2*k+2*d ≤ X.card+(Y i).card
  · left
    let a := fun i => k+d-(Y i).card
    let b := fun i => (Y i).card-d
    apply matching_from_three_cuts R E cover X Y ds pure a b k d e (k+d-24*e) err
    · intro i; dsimp [a]; have := upper i; omega
    · intro i; dsimp [b]; have := medium i; omega
    · intro i; dsimp [a,b]; have := upper i; have := medium i; omega
    · intro i; dsimp [a]; exact Nat.sub_le_sub_left (medium i) _
    · intro i; dsimp [a,b]; have := medium i; have := upper i; have := room i; omega
    · intro i; dsimp [b]; have := medium i; omega
    · intro i; have := medium i; omega
    · have := upper 0; have := upper 1; have := upper 2
      have := medium 0
      dsimp [a]; omega
  · right
    push Not at room
    obtain ⟨j,hj⟩ := room
    refine ⟨j,hj,?_⟩
    have u0 := upper 0; have u1 := upper 1; have u2 := upper 2
    intro i ne
    have cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by fin_cases z <;> decide
    rcases cases j with rfl | rfl | rfl <;> rcases cases i with rfl | rfl | rfl <;> omega

end Erdos556.FourBlockSizes
