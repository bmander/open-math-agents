import research.Erdos556.ReducedCases

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- A cross-colour attached to the large class X through Y has few edges
inside X when the target matching cannot be extended through Y. -/
structure Attachment {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) (i : Fin 3) (X Y : Finset I) (k d a : ℕ) : Prop where
  disjoint : Disjoint X Y
  pure : exclusive R i X Y
  room : a < k ∧ 2*a+(k-a)+d ≤ X.card ∧ (k-a)+d ≤ Y.card ∧ 2*d < Y.card

/-- Split X in two. Almost every pair across the split carries exclusively
the third colour if the other two colours have few internal edges.
The estimate uses ordered pairs and does not charge the diagonal. -/
theorem split_exceptions {I : Type*} [Fintype I] [DecidableEq I]
    (R : Fin 3 → SimpleGraph I) [∀ i, DecidableRel (R i).Adj]
    (E : Finset (I × I)) (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    (σ : Equiv.Perm (Fin 3)) (A B X : Finset I) (hAB : Disjoint A B) (hA : A ⊆ X) (hB : B ⊆ X)
    {m₁ m₂ : ℕ} (h₁ : ((R (σ 1)).interedges X X).card ≤ m₁)
    (h₂ : ((R (σ 2)).interedges X X).card ≤ m₂) :
    ∃ F ⊆ A ×ˢ B, F.card ≤ E.card + m₁ + m₂ ∧
      ∀ xy ∈ A ×ˢ B, xy ∉ F → (R (σ 0)).Adj xy.1 xy.2 ∧
        ∀ j, j ≠ σ 0 → ¬(R j).Adj xy.1 xy.2 := by
  classical
  let D := E ∪ (R (σ 1)).interedges X X ∪ (R (σ 2)).interedges X X
  refine ⟨(A ×ˢ B) ∩ D,inter_subset_left,?_,?_⟩
  · have le := (card_le_card (inter_subset_right (s₁ := A ×ˢ B) (s₂ := D))).trans (card_union_le _ _)
    have le' := card_union_le E ((R (σ 1)).interedges X X)
    omega
  · intro xy hxy hf
    have hD : xy ∉ D := fun h => hf (mem_inter.mpr ⟨hxy,h⟩)
    obtain ⟨ha,hb⟩ := mem_product.mp hxy
    have hnE : xy ∉ E := fun h => hD (mem_union_left _ (mem_union_left _ h))
    have no₁ : ¬(R (σ 1)).Adj xy.1 xy.2 := fun h => hD (mem_union_left _ (mem_union_right _
      ((R (σ 1)).mem_interedges_iff.mpr ⟨hA ha,hB hb,h⟩)))
    have no₂ : ¬(R (σ 2)).Adj xy.1 xy.2 := fun h => hD (mem_union_right _
      ((R (σ 2)).mem_interedges_iff.mpr ⟨hA ha,hB hb,h⟩))
    have only (j : Fin 3) (hj : (R j).Adj xy.1 xy.2) : j = σ 0 := by
      obtain ⟨u,rfl⟩ := σ.surjective j
      fin_cases u
      · rfl
      · exact (no₁ hj).elim
      · exact (no₂ hj).elim
    have hpair : (xy.1,xy.2) ∉ E := hnE
    obtain ⟨j,hj⟩ := cover xy.1 xy.2 (hAB.forall_ne_finset ha hb) hpair
    exact ⟨only j hj ▸ hj,fun i hn hi => hn (only i hi)⟩

/-- Applying the cycle-free internal edge bound to two attachments yields
the designated EC2 density estimate between the two parts of X. This is the
colour-forcing step in the small-fourth-class configuration. -/
theorem split_density {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (k d : ℕ) (σ : Equiv.Perm (Fin 3)) (A B X Y Z : Finset I)
    (hAB : Disjoint A B) (hA : A ⊆ X) (hB : B ⊆ X) (E : Finset (I × I)) (a₁ a₂ : ℕ)
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (internal : InternalBound (palette c p η τ) k d)
    (one : Attachment (palette c p η τ) (σ 1) X Y k d a₁)
    (two : Attachment (palette c p η τ) (σ 2) X Z k d a₂)
    (budget : ((E.card + (4*(a₁-1)+2*d)*X.card + (4*(a₂-1)+2*d)*X.card : ℕ) : ℝ) ≤
      β*A.card*B.card) :
    ∑ xy ∈ A ×ˢ B, (1 - ((c (σ 0)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*A.card*B.card := by
  classical
  let R := palette c p η τ
  have bound (i : Fin 3) (Y : Finset I) (a : ℕ) (h : Attachment R i X Y k d a) :
      ((R i).interedges X X).card ≤ (4*(a-1)+2*d)*X.card := by
    obtain ⟨ds,he,ha,hx,hy,hw⟩ := h
    exact internal i X Y a (k-a) ds he (by omega) (by omega) hx hy hw
  obtain ⟨F,hF,hcount,exclusiveF⟩ := split_exceptions R E cover σ A B X hAB hA hB
    (bound (σ 1) Y a₁ one) (bound (σ 2) Z a₂ two)
  exact exclusive_blocks c hc p hne hdis hτ (σ 0) A B F hF
    ((by exact_mod_cast hcount : (F.card:ℝ) ≤ ((E.card + (4*(a₁-1)+2*d)*X.card +
      (4*(a₂-1)+2*d)*X.card : ℕ) : ℝ)).trans budget) exclusiveF

end Erdos556.ThreeBlock
