import research.Erdos556.ThreeBlock

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ReducedCases

namespace Erdos556.ThreeBlock

/-- Enlarging an exclusive class by arbitrary vertices charges only the new rows. -/
theorem enlarged_cut_density {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (i : Fin 3) (X Y C : Finset I) (ds : Disjoint X Y)
    (pure : exclusive (palette c p η τ) i X Y) (E : Finset (I × I))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (palette c p η τ j).Adj x y)
    (budget : ((E.card + (C \ Y).card * X.card : ℕ) : ℝ) ≤ β*C.card*X.card) :
    ∑ xy ∈ C ×ˢ X, (1 - ((c i).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*C.card*X.card := by
  classical
  let D := E ∪ ((C \ Y) ×ˢ X)
  let F := (C ×ˢ X) ∩ D
  have size : F.card ≤ E.card + (C \ Y).card * X.card := by
    simpa only [card_product] using
      (card_le_card (inter_subset_right (s₁ := C ×ˢ X) (s₂ := D))).trans (card_union_le _ _)
  have realSize : (F.card : ℝ) ≤ ((E.card + (C \ Y).card * X.card : ℕ) : ℝ) := by exact_mod_cast size
  apply exclusive_blocks c hc p hne hdis hτ i C X F inter_subset_left (realSize.trans budget)
  intro xy hxy hf
  obtain ⟨hC,hX⟩ := mem_product.mp hxy
  have hD : xy ∉ D := fun h => hf (mem_inter.mpr ⟨hxy,h⟩)
  have hY : xy.1 ∈ Y := by
    by_contra hy
    exact hD (mem_union_right _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨hC,hy⟩,hX⟩))
  have nE : (xy.1,xy.2) ∉ E := fun h => hD (mem_union_left _ h)
  have only (j) (hj : (palette c p η τ j).Adj xy.1 xy.2) : j = i :=
    pure _ hX _ hY j hj.symm
  obtain ⟨j,hj⟩ := cover _ _ (ds.symm.forall_ne_finset hY hX) nE
  exact ⟨only j hj ▸ hj,fun j neq hj => neq (only j hj)⟩

/-- In the small-fourth-class configuration, split the largest class X and
assign every uncovered cluster to the class containing Y. This gives a total
four-class labelling, all three EC2 density bounds, and a uniform size bound q. -/
theorem ec2_of_three_blocks {V I : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj]
    (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (p : I → Finset V) (hne : ∀ u, (p u).Nonempty) (hdis : Pairwise fun u v => Disjoint (p u) (p v))
    (η τ β : ℝ) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (k d q : ℕ) (σ : Equiv.Perm (Fin 3)) (X Y Z : Finset I)
    (yz : Disjoint Y Z) (E : Finset (I × I)) (a₁ a₂ : ℕ)
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ i, (palette c p η τ i).Adj x y)
    (internal : InternalBound (palette c p η τ) k d)
    (one : Attachment (palette c p η τ) (σ 1) X Y k d a₁)
    (two : Attachment (palette c p η τ) (σ 2) X Z k d a₂)
    (hx : 2*q ≤ X.card) (hy : q ≤ Y.card) (hz : q ≤ Z.card)
    (budget : ((E.card + (4*(a₁-1)+2*d)*X.card + (4*(a₂-1)+2*d)*X.card +
      (univ \ (X ∪ Y ∪ Z)).card * X.card : ℕ) : ℝ) ≤ β*q*q) :
    ∃ g : I → Fin 4,
      let S := fun j => univ.filter (fun x => g x = j)
      let dense := fun (i : Fin 3) (A B : Finset I) =>
        ∑ xy ∈ A ×ˢ B, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
          (β+2*τ)*A.card*B.card
      (∀ j, q ≤ (S j).card) ∧ dense 0 (S 0) (S 1) ∧
        dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1) := by
  classical
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq (s := X) (by omega : q ≤ X.card)
  let B := X \ A
  let C := univ \ (X ∪ Z)
  have hB : B ⊆ X := sdiff_subset
  have hb : q ≤ B.card := by rw [show B = X \ A from rfl,card_sdiff_of_subset hA,ha]; omega
  have yC : Y ⊆ C := by
    intro u hu
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim
      (fun h => Finset.disjoint_left.mp one.disjoint h hu) (fun h => Finset.disjoint_left.mp yz hu h)⟩
  have hC := hy.trans (card_le_card yC)
  have omittedRows : C \ Y = univ \ (X ∪ Y ∪ Z) := by ext u; simp [C]; tauto
  have big (U T : Finset I) (hu : q ≤ U.card) (ht : q ≤ T.card) :
      β*(q:ℝ)*q ≤ β*U.card*T.card := by gcongr
  let g := fun u : I => if u ∈ A then (0 : Fin 4) else if u ∈ X then 1 else if u ∈ Z then 3 else 2
  let S := fun j => univ.filter (fun u => g u = j)
  have idsA : S 0 = A := by ext u; simp [S,g]; split_ifs <;> simp_all
  have idsB : S 1 = B := by ext u; simp [S,g,B]; split_ifs <;> simp_all
  have idsC : S 2 = C := by ext u; simp [S,g,C]; split_ifs <;> simp_all [hA _]
  have idsZ : S 3 = Z := by
    ext u
    have za (h : u ∈ Z) : u ∉ A := fun ha => Finset.disjoint_left.mp two.disjoint (hA ha) h
    have zx (h : u ∈ Z) : u ∉ X := fun hx => Finset.disjoint_left.mp two.disjoint hx h
    simp [S,g]
    split_ifs <;> simp_all
  have un : A ∪ B = X := union_sdiff_of_subset hA
  refine ⟨g,?_⟩
  change (∀ j, q ≤ (S j).card) ∧ _
  refine ⟨?_,?_⟩
  · intro j
    fin_cases j
    · change q ≤ (S 0).card
      rw [idsA,ha]
    · exact idsB ▸ hb
    · exact idsC ▸ hC
    · exact idsZ ▸ hz
  let dense := fun (i : Fin 3) (U T : Finset I) =>
    ∑ xy ∈ U ×ˢ T, (1 - ((c (σ i)).edgeDensity (p xy.1) (p xy.2) : ℝ)) ≤
      (β+2*τ)*U.card*T.card
  change dense 0 (S 0) (S 1) ∧ dense 1 (S 2) (S 0 ∪ S 1) ∧ dense 2 (S 3) (S 0 ∪ S 1)
  rw [idsA,idsB,idsC,idsZ,un]
  refine ⟨split_density c hc p hne hdis η τ β hτ k d σ A B X Y Z ?_ hA hB E a₁ a₂ cover internal one two ?_,
    enlarged_cut_density c hc p hne hdis η τ β hτ (σ 1) X Y C one.disjoint one.pure E cover ?_,
    enlarged_cut_density c hc p hne hdis η τ β hτ (σ 2) X Z Z two.disjoint two.pure E cover ?_⟩
  · exact disjoint_sdiff
  · exact (by exact_mod_cast (Nat.le_add_right _ _) : _ ≤ _).trans (budget.trans (big A B ha.ge hb))
  · rw [omittedRows]
    apply le_trans _ (budget.trans (big C X hC (by omega)))
    exact_mod_cast (by omega : E.card + (univ \ (X ∪ Y ∪ Z)).card * X.card ≤ _)
  · simp only [sdiff_self,bot_eq_empty,card_empty,zero_mul,add_zero]
    apply le_trans _ (budget.trans (big Z X hz (by omega)))
    exact_mod_cast (by omega : E.card ≤ _)

end Erdos556.ThreeBlock
