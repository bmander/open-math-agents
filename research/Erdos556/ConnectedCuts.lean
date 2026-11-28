import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

open Finset SimpleGraph

namespace Erdos556.ConnectedCuts

/-- At least k rows miss at most d neighbors if the total deficit is
too small to support |A| − k + 1 exceptional rows. -/
theorem many_good {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) {d k : ℕ} (hk : k ≤ A.card)
    (hmiss : ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card < (A.card-k+1)*(d+1)) :
    k ≤ (A.filter fun x => (B.filter fun y => ¬G.Adj x y).card ≤ d).card := by
  classical
  let S := A.filter fun x => (B.filter fun y => ¬G.Adj x y).card ≤ d
  have hS : S ⊆ A := filter_subset ..
  have hcut : (A \ S).card * (d+1) ≤ ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card := by
    calc
      _ = ∑ _ ∈ A \ S, (d+1) := by simp
      _ ≤ ∑ x ∈ A \ S, (B.filter fun y => ¬G.Adj x y).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxA,hh⟩ := mem_sdiff.mp hx
        exact Nat.lt_of_not_ge fun h => hh (mem_filter.mpr ⟨hxA,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  change k ≤ S.card
  have h := Nat.lt_of_mul_lt_mul_right (hcut.trans_lt hmiss)
  have := card_sdiff_add_card_eq_card hS
  omega

/-- If every selected row misses at most d partners, two rows see
a common neighbor as soon as there are more than 2d partners. -/
theorem common_neighbor {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) {x z : V} {d : ℕ} (hB : 2*d < B.card)
    (hx : (B.filter fun y => ¬G.Adj x y).card ≤ d)
    (hz : (B.filter fun y => ¬G.Adj z y).card ≤ d) :
    ∃ y ∈ B, G.Adj x y ∧ G.Adj z y := by
  by_contra! h
  have sub : B.filter (G.Adj x) ⊆ B.filter (fun y => ¬G.Adj z y) := by
    intro y hy
    obtain ⟨hy',hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy',h y hy' hxy⟩
  have hdeg := card_filter_add_card_filter_not (s := B) (G.Adj x)
  have hle := card_le_card sub
  omega

/-- A one-sided form of the dense bipartite matching lemma. The matching
has exactly k edges in one component of G. -/
theorem connected_cut_matching_with_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hAB : Disjoint A B)
    {k d : ℕ} (hk : 0 < k) (hA : k ≤ A.card) (hB : k+d ≤ B.card) (hwide : 2*d < B.card)
    (hgood : ∀ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, G.Reachable u v) ∧
      M.verts ⊆ ↑(A ∪ B) ∧ ∃ x ∈ A, x ∈ M.verts := by
  classical
  obtain ⟨S,hSA,hSk⟩ := exists_subset_card_eq hA
  let N := fun x : S => B.filter (G.Adj x.val)
  have hHall : ∀ X : Finset S, X.card ≤ (X.biUnion N).card := by
    intro X
    rcases X.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have hsize : X.card ≤ k := by simpa [hSk] using card_le_univ X
    have hdeg := card_filter_add_card_filter_not (s := B) (G.Adj x.val)
    have hrow := hgood _ (hSA x.property)
    have hN : k ≤ (N x).card := by dsimp [N]; omega
    exact hsize.trans (hN.trans (card_le_card (subset_biUnion_of_mem N hx)))
  obtain ⟨f,hfi,hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hb (x : S) : f x ∈ B := (mem_filter.mp (hf x)).1
  have ha (x : S) : G.Adj x.val (f x) := (mem_filter.mp (hf x)).2
  have hsep : Disjoint (S : Set V) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y,rfl⟩
    exact Finset.disjoint_left.mp hAB (hSA hx) (hb y)
  obtain ⟨M,hM,hm⟩ := Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv hsep
    (Equiv.ofInjective f hfi) ha
  refine ⟨M,hm,?_,?_,?_,?_⟩
  · rw [hM,Set.ncard_union_eq hsep,Set.ncard_range_of_injective hfi]
    simp [hSk, two_mul]
  · obtain ⟨r,hr⟩ := card_pos.mp (hSk.symm ▸ hk)
    have toRoot (v : V) (hv : v ∈ S) : G.Reachable v r := by
      obtain ⟨y,_,hvy,hry⟩ := common_neighbor G B hwide (hgood v (hSA hv)) (hgood r (hSA hr))
      exact hvy.reachable.trans hry.symm.reachable
    have inside (v : V) (hv : v ∈ M.verts) : G.Reachable v r := by
      rw [hM] at hv
      rcases hv with hs | ⟨x,rfl⟩
      · exact toRoot v hs
      · exact (ha x).symm.reachable.trans (toRoot x.val x.property)
    exact fun u hu v hv => (inside u hu).trans (inside v hv).symm

  · intro x hx
    rw [hM] at hx
    rcases hx with hs | ⟨u,rfl⟩
    · exact mem_union_left B (hSA hs)
    · exact mem_union_right A (hb u)
  · obtain ⟨x,hx⟩ := card_pos.mp (hSk.symm ▸ hk)
    exact ⟨x,hSA hx,hM ▸ Set.mem_union_left _ hx⟩

theorem connected_cut_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (hAB : Disjoint A B)
    {k d : ℕ} (hk : 0 < k) (hA : k ≤ A.card) (hB : k+d ≤ B.card) (hwide : 2*d < B.card)
    (hgood : ∀ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, G.Reachable u v) := by
  obtain ⟨M,hm,hn,hc,_,_⟩ := connected_cut_matching_with_support G A B hAB hk hA hB hwide hgood
  exact ⟨M,hm,hn,hc⟩

/-- An exceptional set of ordered pairs bounds the sum of the missing
degrees on any oriented cut on which all other pairs are edges. -/
theorem cut_deficit {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (E : Finset (V × V))
    (hedge : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∉ E → G.Adj x y) :
    ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card ≤ E.card := by
  calc
    _ ≤ ∑ x ∈ A, (E.filter fun xy => xy.1 = x).card := by
      apply sum_le_sum
      intro x hx
      apply card_le_card_of_injOn (fun y => (x,y))
      · intro y hy
        obtain ⟨hyB,hno⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨Classical.byContradiction (fun hE => hno (hedge x hx y hyB hE)), rfl⟩
      · exact (Prod.mk_right_injective x).injOn
    _ = (E.filter fun xy => xy.1 ∈ A).card := sum_card_fiberwise_eq_card_filter E A Prod.fst
    _ ≤ _ := card_filter_le ..

/-- In an almost-complete multicolouring, suppose two different colour
components together leave few vertices outside and neither component is too
large. Their two exclusive regions then carry a connected matching in the
third colour. The integer d bounds the square root of the number of missing
ordered pairs. The statement also permits unions of same-colour components. -/
theorem near_cover_matching {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (U C D : Finset V) (hC : C ⊆ U) (hD : D ⊆ U)
    (closedC : ∀ x ∈ C, ∀ y ∈ U, (R 0).Adj x y → y ∈ C)
    (closedD : ∀ x ∈ D, ∀ y ∈ U, (R 1).Adj x y → y ∈ D)
    (E : Finset (V × V))
    (cover : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d : ℕ} (hdk : d < k) (hE : E.card < (d+1)*(d+1))
    (hcSize : C.card + (U \ (C ∪ D)).card + k + d ≤ U.card)
    (hdSize : D.card + (U \ (C ∪ D)).card + k + d ≤ U.card) :
    ∃ M : (R 2).Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      (∀ u ∈ M.verts, ∀ v ∈ M.verts, (R 2).Reachable u v) := by
  classical
  let A := C \ D
  let B := D \ C
  have hu := card_sdiff_add_card_eq_card (union_subset hC hD)
  have ac : A.card + D.card = (C ∪ D).card := by
    simpa [A] using card_sdiff_add_card C D
  have bc : B.card + C.card = (C ∪ D).card := by
    simpa [B, union_comm] using card_sdiff_add_card D C
  have hA : k+d ≤ A.card := by omega
  have hB : k+d ≤ B.card := by omega
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hgreen : ∀ x ∈ A, ∀ y ∈ B, (x,y) ∉ E → (R 2).Adj x y := by
    intro x hx y hy he
    obtain ⟨hxC,hxD⟩ := mem_sdiff.mp hx
    obtain ⟨hyD,hyC⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi⟩ := cover x (hC hxC) y (hD hyD) (fun h => hyC (h ▸ hxC)) he
    fin_cases i
    · exact (hyC (closedC x hxC y (hD hyD) hi)).elim
    · exact (hxD (closedD y hyD x (hC hxC) hi.symm)).elim
    · exact hi
  have loss := cut_deficit (R 2) A B E hgreen
  have small := loss.trans_lt (hE.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ A.card-k+1)))
  let S := A.filter fun x => (B.filter fun y => ¬(R 2).Adj x y).card ≤ d
  have hS : k ≤ S.card := many_good (R 2) A B (by omega) small
  exact connected_cut_matching (R 2) S B (hAB.mono_left (filter_subset ..)) (by omega) hS hB
    (by omega) (fun _ hx => (mem_filter.mp hx).2)


/-- A pair of components as in Lemma 13 of Gyárfás, Ruszinkó, Sárközy and
Szemerédi. The first two colours have no edges leaving C and D respectively.
Maximality of their union is needed only when we replace one of these sets
by the third-colour component through a point of their intersection. -/
theorem component_pair_dichotomy {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    (C D : Finset V) (hCD : (C ∩ D).Nonempty)
    (cClosed : ∀ x ∈ C, ∀ y, (R 0).Adj x y → y ∈ C)
    (dClosed : ∀ x ∈ D, ∀ y, (R 1).Adj x y → y ∈ D)
    {k d : ℕ} (hdk : d < k)
    (holes : ∀ x : V, (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(R i).Adj x y).card ≤ d)
    (cSize : C.card + k + 5*d ≤ Fintype.card V)
    (dSize : D.card + k + 5*d ≤ Fintype.card V)
    (optimal : ∀ r ∈ C ∩ D, ∀ K : Finset V, (∀ x, x ∈ K ↔ (R 2).Reachable r x) →
      (C ∪ K).card ≤ (C ∪ D).card ∧ (D ∪ K).card ≤ (C ∪ D).card ∧
      K.card + d < Fintype.card V) :
    (∃ M : (R 2).Subgraph, M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R 2).Reachable u v) ∨
    (∃ K : Finset V, (∀ x ∈ K, ∀ y, (R 2).Adj x y → y ∈ K) ∧
      C ∩ D ⊆ K ∧ Disjoint (C \ D) K ∧ Disjoint (D \ C) K ∧
      ((univ \ (C ∪ D)) \ K).card ≤ d ∧
      2*d < (C \ D).card ∧ 2*d < (D \ C).card ∧ 2*d < ((univ \ (C ∪ D)) ∩ K).card) := by
  classical
  let I := C ∩ D
  let A := C \ D
  let B := D \ C
  let O := univ \ (C ∪ D)
  have ab : Disjoint A B := by
    exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have abgreen (x) (hx : x ∈ A) (y) (hy : y ∈ B) (j : Fin 3) (hj : (R j).Adj x y) : j = 2 := by
    obtain ⟨xc,xd⟩ := mem_sdiff.mp hx
    obtain ⟨yd,yc⟩ := mem_sdiff.mp hy
    fin_cases j
    · exact (yc (cClosed x xc y hj)).elim
    · exact (xd (dClosed y yd x hj.symm)).elim
    · rfl
  have row (S : Finset V) (x : V) (hxs : x ∉ S)
      (force : ∀ y ∈ S, ∀ j, (R j).Adj x y → j = 2) :
      (S.filter fun y => ¬(R 2).Adj x y).card ≤ d := by
    apply (card_le_card ?_).trans (holes x)
    intro y hy
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨mem_univ _,fun h => hxs (h ▸ hy),fun j hj => ?_⟩
    exact hn (force y hy j hj ▸ hj)
  have rowsAB (x) (hx : x ∈ A) := row B x (fun h => Finset.disjoint_left.mp ab hx h) (abgreen x hx)
  have rowsBA (y) (hy : y ∈ B) := row A y (fun h => Finset.disjoint_left.mp ab h hy)
    (fun x hx j hj => abgreen x hx y hy j hj.symm)
  have total : O.card + (C ∪ D).card = Fintype.card V := by
    simpa [O] using card_sdiff_add_card_eq_card (subset_univ (C ∪ D))
  have ac : A.card + D.card = (C ∪ D).card := card_sdiff_add_card C D
  have bc : B.card + C.card = (C ∪ D).card := by simpa [B,union_comm] using card_sdiff_add_card D C
  by_cases small : O.card ≤ 4*d
  · exact Or.inl (connected_cut_matching (R 2) A B ab (by omega) (by omega) (by omega) (by omega) rowsAB)
  right
  obtain ⟨r,hr⟩ := hCD
  let K := univ.filter fun x => (R 2).Reachable r x
  have hK (x) : x ∈ K ↔ (R 2).Reachable r x := by simp [K]
  obtain ⟨optC,optD,cap⟩ := optimal r hr K hK
  have closeK (x) (hx : x ∈ K) (y) (hxy : (R 2).Adj x y) : y ∈ K :=
    (hK y).mpr (((hK x).mp hx).trans hxy.reachable)
  have rowsIO (x) (hx : x ∈ I) : (O.filter fun y => ¬(R 2).Adj x y).card ≤ d := by
    obtain ⟨xc,xd⟩ := mem_inter.mp hx
    apply row
    · exact fun h => (mem_sdiff.mp h).2 (mem_union_left D xc)
    intro y hy j hj
    have outside := (mem_sdiff.mp hy).2
    fin_cases j
    · exact (outside (mem_union_left D (cClosed x xc y hj))).elim
    · exact (outside (mem_union_right C (dClosed x xd y hj))).elim
    · rfl
  have iK : I ⊆ K := by
    intro x hx
    obtain ⟨y,_,hry,hxy⟩ := common_neighbor (R 2) O (by omega) (rowsIO r hr) (rowsIO x hx)
    exact (hK x).mpr (hry.reachable.trans hxy.symm.reachable)
  have outsideLoss : (O \ K).card ≤ d := by
    apply (card_le_card ?_).trans (rowsIO r hr)
    intro y hy
    obtain ⟨hyO,hno⟩ := mem_sdiff.mp hy
    exact mem_filter.mpr ⟨hyO, fun he => hno ((hK y).mpr he.reachable)⟩
  let T := O ∩ K
  have tcard : (O \ K).card + T.card = O.card := card_sdiff_add_card_inter O K
  have tC : T ⊆ K \ C := by
    intro x hx
    obtain ⟨xo,xk⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xk,fun xc => (mem_sdiff.mp xo).2 (mem_union_left D xc)⟩
  have tD : T ⊆ K \ D := by
    intro x hx
    obtain ⟨xo,xk⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xk,fun xd => (mem_sdiff.mp xo).2 (mem_union_right C xd)⟩
  have bigA : 2*d < A.card := by
    have h := card_le_card tD
    have u : (K \ D).card + D.card = (D ∪ K).card := by simpa [union_comm] using card_sdiff_add_card K D
    omega
  have bigB : 2*d < B.card := by
    have h := card_le_card tC
    have u : (K \ C).card + C.card = (C ∪ K).card := by simpa [union_comm] using card_sdiff_add_card K C
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have toA (x) (hx : x ∈ A) : (R 2).Reachable a x := by
    obtain ⟨y,_,hay,hxy⟩ := common_neighbor (R 2) B bigB (rowsAB a ha) (rowsAB x hx)
    exact hay.reachable.trans hxy.symm.reachable
  have toB (y) (hy : y ∈ B) : (R 2).Reachable a y := by
    have count := card_filter_add_card_filter_not (s := A) ((R 2).Adj y)
    have loss := rowsBA y hy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.filter ((R 2).Adj y)).card by omega)
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    exact (toA x hx).trans hxy.symm.reachable
  have aOut : a ∉ K := by
    intro haK
    have reachIn (x) (hax : (R 2).Reachable a x) := (hK x).mpr (((hK a).mp haK).trans hax)
    have sub : univ \ K ⊆ O \ K := by
      intro x hx
      obtain ⟨_,hn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,hn⟩
      intro hu
      rcases mem_union.mp hu with xc | xd
      · by_cases xd : x ∈ D
        · exact hn (iK (mem_inter.mpr ⟨xc,xd⟩))
        · exact hn (reachIn x (toA x (mem_sdiff.mpr ⟨xc,xd⟩)))
      · by_cases xc : x ∈ C
        · exact hn (iK (mem_inter.mpr ⟨xc,xd⟩))
        · exact hn (reachIn x (toB x (mem_sdiff.mpr ⟨xd,xc⟩)))
    have loss := (card_le_card sub).trans outsideLoss
    have hu : (univ \ K).card + K.card = Fintype.card V := by
      simpa using card_sdiff_add_card_eq_card (subset_univ K)
    omega
  have out (x) (hax : (R 2).Reachable a x) : x ∉ K :=
    fun hx => aOut ((hK a).mpr (((hK x).mp hx).trans hax.symm))
  exact ⟨K,closeK,iK,Finset.disjoint_left.mpr (fun x hx => out x (toA x hx)),
    Finset.disjoint_left.mpr (fun x hx => out x (toB x hx)),outsideLoss,bigA,bigB,by change 2*d < T.card; omega⟩


/-- Connected component of a root, represented by a finset of vertices. -/
noncomputable def component {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) : Finset V := by
  classical exact univ.filter (G.Reachable r)

theorem mem_component {V : Type*} [Fintype V] (G : SimpleGraph V) (r x : V) :
    x ∈ component G r ↔ G.Reachable r x := by classical simp [component]

/-- All edges present between the two classes have the indicated colour.
The three graphs may overlap elsewhere. -/
def exclusive {V : Type*} (R : Fin 3 → SimpleGraph V) (i : Fin 3) (X Y : Finset V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ j, (R j).Adj x y → j = i

/-- Four disjoint classes with the six exclusive cuts of a one-factorization of K₄.
The parameter exc bounds the number of uncovered vertices. -/
def FourBlocks {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (d exc : ℕ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 3)) (I A B T : Finset V),
      I.Nonempty ∧ 2*d < A.card ∧ 2*d < B.card ∧ 2*d < T.card ∧
      (univ \ (I ∪ A ∪ B ∪ T)).card ≤ exc ∧
      Disjoint I A ∧ Disjoint (I ∪ A) B ∧ Disjoint (I ∪ A ∪ B) T ∧
      exclusive R (σ 0) I A ∧ exclusive R (σ 0) B T ∧
      exclusive R (σ 1) I B ∧ exclusive R (σ 1) A T ∧
      exclusive R (σ 2) I T ∧ exclusive R (σ 2) A B

/-- Integer version of the small-component dichotomy in GRSS Lemma 13.
Outside at most d vertices, all six cuts have the K₄ factorization colours.
The class order is I, A, B, T in the proof (red on IA and BT). -/
theorem small_components {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj]
    {k d : ℕ} (hdk : d < k)
    (holes : ∀ x : V, (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(R i).Adj x y).card ≤ d)
    (small : ∀ i r, (component (R i) r).card + k + 5*d ≤ Fintype.card V) :
    (∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) ∨
    FourBlocks R d d := by
  classical
  let score := fun z : V × Equiv.Perm (Fin 3) =>
    ((component (R (z.2 0)) z.1) ∪ (component (R (z.2 1)) z.1)).card
  obtain ⟨⟨r,σ⟩,_,hmax⟩ := exists_max_image univ score univ_nonempty
  let Q := fun j => R (σ j)
  let C := component (Q 0) r
  let D := component (Q 1) r
  have close (i : Fin 3) (x : V) (hx : x ∈ component (Q i) r) (y : V)
      (he : (Q i).Adj x y) : y ∈ component (Q i) r :=
    (mem_component ..).mpr (((mem_component ..).mp hx).trans he.reachable)
  have hr : (C ∩ D).Nonempty := ⟨r,mem_inter.mpr ⟨(mem_component ..).mpr .rfl,
    (mem_component ..).mpr .rfl⟩⟩
  have holesQ (x : V) : (univ.filter fun y => x ≠ y ∧ ∀ i, ¬(Q i).Adj x y).card ≤ d := by
    apply (card_le_card ?_).trans (holes x)
    intro y hy
    obtain ⟨_,hne,hn⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,hne,fun j => by simpa [Q] using hn (σ.symm j)⟩
  have same (i : Fin 3) (s : V) (hs : s ∈ component (Q i) r) :
      component (Q i) s = component (Q i) r := by
    ext x
    rw [mem_component,mem_component]
    have hrs := (mem_component ..).mp hs
    exact ⟨hrs.trans,hrs.symm.trans⟩
  have best (s) (hs : s ∈ C ∩ D) (K : Finset V)
      (hK : ∀ x, x ∈ K ↔ (Q 2).Reachable s x) :
      (C ∪ K).card ≤ (C ∪ D).card ∧ (D ∪ K).card ≤ (C ∪ D).card ∧ K.card + d < Fintype.card V := by
    have eK : K = component (Q 2) s := Finset.ext fun x => (hK x).trans (mem_component ..).symm
    rw [eK]
    have eC := same 0 s (mem_inter.mp hs).1
    have eD := same 1 s (mem_inter.mp hs).2
    have m₁ := hmax (s, (Equiv.swap (1 : Fin 3) 2).trans σ) (mem_univ _)
    have m₂ := hmax (s, (Equiv.swap (0 : Fin 3) 2).trans σ) (mem_univ _)
    have l₁ : (component (Q 0) s ∪ component (Q 2) s).card ≤ (C ∪ D).card := by
      simpa [score, Q, C, D, Equiv.swap_apply_def] using m₁
    have l₂ : (component (Q 2) s ∪ component (Q 1) s).card ≤ (C ∪ D).card := by
      simpa [score, Q, C, D, Equiv.swap_apply_def] using m₂
    have cap := small (σ 2) s
    change (component (Q 2) s).card + k + 5*d ≤ _ at cap
    rw [eC] at l₁
    rw [eD, union_comm (component (Q 2) s)] at l₂
    exact ⟨l₁,l₂, by omega⟩
  rcases component_pair_dichotomy Q C D hr (close 0) (close 1) hdk holesQ
    (small (σ 0) r) (small (σ 1) r) best with hm | hblocks
  · obtain ⟨M,hM,hk,hconn⟩ := hm
    exact Or.inl ⟨σ 2,M,hM,hk,hconn⟩
  right
  obtain ⟨K,ck,iK,ak,bk,hmiss,hA,hB,hT⟩ := hblocks
  let I := C ∩ D
  let A := C \ D
  let B := D \ C
  let T := (univ \ (C ∪ D)) ∩ K
  have covers : univ \ (I ∪ A ∪ B ∪ T) = (univ \ (C ∪ D)) \ K := by
    ext x
    simp only [I,A,B,T,mem_sdiff,mem_union,mem_inter,mem_univ,true_and]
    tauto
  have dis₁ : Disjoint I A := by
    apply Finset.disjoint_left.mpr
    exact fun _ hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have dis₂ : Disjoint (I ∪ A) B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hi | ha
    · exact (mem_sdiff.mp hy).2 (mem_inter.mp hi).1
    · exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hy).1
  have dis₃ : Disjoint (I ∪ A ∪ B) T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    have hn := (mem_sdiff.mp (mem_inter.mp ht).1).2
    rcases mem_union.mp hx with h | hb
    · rcases mem_union.mp h with hi | ha
      · exact hn (mem_union_left D (mem_inter.mp hi).1)
      · exact hn (mem_union_left D (mem_sdiff.mp ha).1)
    · exact hn (mem_union_right C (mem_sdiff.mp hb).1)
  refine ⟨σ,I,A,B,T,hr,hA,hB,hT,covers ▸ hmiss,dis₁,dis₂,dis₃,?_⟩
  have status (i : Fin 3) (X : Finset V) (cl : ∀ a ∈ X, ∀ b, (Q i).Adj a b → b ∈ X)
      {x y : V} (h : (Q i).Adj x y) : x ∈ X ↔ y ∈ X :=
    ⟨fun hx => cl x hx y h, fun hy => cl y hy x h.symm⟩
  have flagsI {x : V} (hx : x ∈ I) : x ∈ C ∧ x ∈ D ∧ x ∈ K :=
    ⟨(mem_inter.mp hx).1,(mem_inter.mp hx).2,iK hx⟩
  have flagsA {x : V} (hx : x ∈ A) : x ∈ C ∧ x ∉ D ∧ x ∉ K :=
    ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2,Finset.disjoint_left.mp ak hx⟩
  have flagsB {x : V} (hx : x ∈ B) : x ∉ C ∧ x ∈ D ∧ x ∉ K :=
    ⟨(mem_sdiff.mp hx).2,(mem_sdiff.mp hx).1,Finset.disjoint_left.mp bk hx⟩
  have flagsT {x : V} (hx : x ∈ T) : x ∉ C ∧ x ∉ D ∧ x ∈ K := by
    obtain ⟨ho,hk⟩ := mem_inter.mp hx
    have hn := (mem_sdiff.mp ho).2
    exact ⟨fun hc => hn (mem_union_left D hc),fun hd => hn (mem_union_right C hd),hk⟩
  have force {i : Fin 3} {X Y : Finset V}
      (e : ∀ x ∈ X, ∀ y ∈ Y, ∀ j, (Q j).Adj x y → j = i) : exclusive R (σ i) X Y := by
    intro x hx y hy j h
    obtain ⟨u,rfl⟩ := σ.surjective j
    exact congrArg σ (e x hx y hy u h)
  have red {x y : V} (he : (Q 0).Adj x y) : x ∈ C ↔ y ∈ C := status 0 C (close 0) he
  have blue {x y : V} (he : (Q 1).Adj x y) : x ∈ D ↔ y ∈ D := status 1 D (close 1) he
  have green {x y : V} (he : (Q 2).Adj x y) : x ∈ K ↔ y ∈ K := status 2 K ck he
  refine ⟨force ?_,force ?_,force ?_,force ?_,force ?_,force ?_⟩ <;>
    intro x hx y hy j he
  all_goals
    first | obtain ⟨xc,xd,xk⟩ := flagsI hx | obtain ⟨xc,xd,xk⟩ := flagsA hx |
      obtain ⟨xc,xd,xk⟩ := flagsB hx
    first | obtain ⟨yc,yd,yk⟩ := flagsA hy | obtain ⟨yc,yd,yk⟩ := flagsB hy |
      obtain ⟨yc,yd,yk⟩ := flagsT hy
    fin_cases j <;> first | rfl | exact False.elim (by
      first | exact yc ((red he).mp xc) | exact xc ((red he).mpr yc) |
        exact yd ((blue he).mp xd) | exact xd ((blue he).mpr yd) |
        exact yk ((green he).mp xk) | exact xk ((green he).mpr yk))


/-- Delete at most s high-defect vertices from a graph in which the missing
ordered pairs are covered by an exception set of size below (s+1)(d+1). -/
theorem trim {V : Type*} [Fintype V] [DecidableEq V] (E : Finset (V × V)) {s d : ℕ}
    (hE : E.card < (s+1)*(d+1)) :
    ∃ Z : Finset V, Fintype.card V ≤ Z.card + s ∧
      ∀ x ∈ Z, (E.filter fun xy => xy.1 = x).card ≤ d := by
  let Z := (univ : Finset V).filter fun x => (E.filter fun xy => xy.1 = x).card ≤ d
  refine ⟨Z,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have bound : (univ \ Z).card * (d+1) ≤ E.card := by
    calc
      _ = ∑ _ ∈ univ \ Z, (d+1) := by simp
      _ ≤ ∑ x ∈ univ \ Z, (E.filter fun xy => xy.1 = x).card := by
        apply sum_le_sum
        intro x hx
        exact Nat.lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ ≤ ∑ x : V, (E.filter fun xy => xy.1 = x).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
      _ = _ := by simpa using sum_card_fiberwise_eq_card_filter E univ Prod.fst
  have h := Nat.lt_of_mul_lt_mul_right (bound.trans_lt hE)
  have total : (univ \ Z).card + Z.card = Fintype.card V := by
    simpa using card_sdiff_add_card_eq_card (subset_univ Z)
  omega

/-- Push an exclusive four-block partition from an induced subgraph back
to the original graph, charging all deleted vertices to the exception set. -/
theorem FourBlocks.of_induce {V : Type*} [Fintype V] [DecidableEq V] (R : Fin 3 → SimpleGraph V)
    (Z : Finset V) {d exc s : ℕ} (hz : Fintype.card V ≤ Z.card + s)
    (h : FourBlocks (fun i => (R i).induce (Z : Set V)) d exc) : FourBlocks R d (exc+s) := by
  classical
  obtain ⟨σ,I,A,B,T,hI,hA,hB,hT,hmiss,dis₁,dis₂,dis₃,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  let f : Z ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have transport {i : Fin 3} {X Y : Finset Z}
      (e : exclusive (fun j => (R j).induce (Z : Set V)) i X Y) : exclusive R i (X.map f) (Y.map f) := by
    intro x hx y hy j hj
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
    exact e u hu v hv j hj
  refine ⟨σ,I.map f,A.map f,B.map f,T.map f,hI.map,by simpa using hA,by simpa using hB,
    by simpa using hT,?_,(disjoint_map f).mpr dis₁,?_,?_,transport h₁,transport h₂,
    transport h₃,transport h₄,transport h₅,transport h₆⟩
  · have orig := card_sdiff_add_card_eq_card (subset_univ (I ∪ A ∪ B ∪ T))
    simp only [card_univ] at orig
    change (univ \ (I ∪ A ∪ B ∪ T)).card + (I ∪ A ∪ B ∪ T).card = Fintype.card (Z : Set V) at orig
    have hcard : Fintype.card (Z : Set V) = Z.card := Fintype.card_coe Z
    rw [← map_union, ← map_union, ← map_union,card_sdiff_of_subset (subset_univ _),card_map,card_univ]
    omega
  · rw [← map_union]; exact (disjoint_map f).mpr dis₂
  · rw [← map_union,← map_union]; exact (disjoint_map f).mpr dis₃

/-- Small-component stability with a global bound on the irregular pairs.
A vertex may have arbitrarily many irregular partners before the trimming step. -/
theorem small_components_of_few_missing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V))
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d s : ℕ} (hdk : d < k) (hE : E.card < (s+1)*(d+1))
    (cap : ∀ i r, (component (R i) r).card + k + 5*d + s ≤ Fintype.card V) :
    (∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v) ∨ FourBlocks R d (d+s) := by
  classical
  obtain ⟨Z,hsize,hrow⟩ := trim E hE
  let Q := fun i => (R i).induce (Z : Set V)
  have zpos : 0 < Z.card := by have := cap 0 (Classical.arbitrary V); omega
  have : Nonempty Z := Finset.Nonempty.coe_sort (card_pos.mp zpos)
  let emb (i : Fin 3) : Q i ↪g R i := Embedding.induce (Z : Set V)
  have qholes (x : Z) : (univ.filter fun y : Z => x ≠ y ∧ ∀ i, ¬(Q i).Adj x y).card ≤ d := by
    apply (Finset.card_le_card_of_injOn (t := E.filter fun xy => xy.1 = x.val)
      (fun y : Z => (x.val,y.val)) ?_ ?_).trans (hrow x.val x.property)
    · intro y hy
      obtain ⟨_,hne,hn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,rfl⟩
      by_contra h
      obtain ⟨i,hi⟩ := cover x.val y.val (fun he => hne (Subtype.ext he)) h
      exact hn i hi
    · exact ((Prod.mk_right_injective x.val).comp Subtype.val_injective).injOn
  have qcap (i : Fin 3) (x : Z) : (component (Q i) x).card + k + 5*d ≤ Fintype.card Z := by
    have le : (component (Q i) x).card ≤ (component (R i) x.val).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro y hy
      exact (mem_component ..).mpr (((mem_component ..).mp hy).map (emb i).toHom)
    have := cap i x.val
    rw [Fintype.card_coe]
    omega
  rcases small_components Q hdk qholes qcap with hm | hf
  · obtain ⟨i,M,hM,hn,hconn⟩ := hm
    refine Or.inl ⟨i,M.map (emb i).toHom,hM.map _ (emb i).injective,?_,?_⟩
    · exact (Set.ncard_image_of_injective (f := (emb i).toHom) M.verts (emb i).injective).trans hn
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (hconn x hx y hy).map (emb i).toHom
  · exact Or.inr (hf.of_induce R Z hsize)


/-- Two disjoint classes with an exclusive cut, both large enough to
absorb the missing pairs. -/
def OversizedCut {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) (k d : ℕ) : Prop :=
  ∃ (i : Fin 3) (X Y : Finset V), Disjoint X Y ∧ k+d ≤ X.card ∧ k+d ≤ Y.card ∧ exclusive R i X Y

/-- The two-large-classes subcase of the four-partition analysis. This
uses only a total exception bound, even if its pairs concentrate in a few rows. -/
theorem matching_of_oversized_cut {V : Type*} [Fintype V] [DecidableEq V]
    (R : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V))
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ i, (R i).Adj x y)
    {k d : ℕ} (hdk : d < k) (hE : E.card < (d+1)*(d+1)) (hcut : OversizedCut R k d) :
    ∃ (i : Fin 3) (M : (R i).Subgraph), M.IsMatching ∧ M.verts.ncard = 2*k ∧
      ∀ u ∈ M.verts, ∀ v ∈ M.verts, (R i).Reachable u v := by
  classical
  obtain ⟨i,X,Y,hXY,hX,hY,he⟩ := hcut
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : (R i).Adj x y := by
    obtain ⟨j,h⟩ := cover x y (hXY.forall_ne_finset hx hy) hxy
    exact he x hx y hy j h ▸ h
  have loss := cut_deficit (R i) X Y E cross
  have small := loss.trans_lt (hE.trans_le (Nat.mul_le_mul_right (d+1) (by omega : d+1 ≤ X.card-k+1)))
  let S := X.filter fun x => (Y.filter fun y => ¬(R i).Adj x y).card ≤ d
  have hS : k ≤ S.card := many_good (R i) X Y (by omega) small
  exact ⟨i,connected_cut_matching (R i) S Y (hXY.mono_left (filter_subset ..)) (by omega) hS hY
    (by omega) (fun _ hx => (mem_filter.mp hx).2)⟩


/-- Extend a matching inside one block using unused vertices and an exclusive
cut to another block (GRSS, Subcase 1.2). The internal matching need not
itself be connected. All the vertices reach a common anchor across the cut. -/
theorem extend_internal_matching {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) (hXY : Disjoint X Y)
    (M : G.Subgraph) (hM : M.IsMatching) (hin : M.verts ⊆ ↑X)
    {a b d : ℕ} (hsize : M.verts.ncard = 2*a) (hb : 0 < b)
    (hx : 2*a+b ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (rows : ∀ x ∈ X, (Y.filter fun y => ¬G.Adj x y).card ≤ d) :
    ∃ N : G.Subgraph, M ≤ N ∧ N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      (∀ u ∈ N.verts, ∀ v ∈ N.verts, G.Reachable u v) := by
  classical
  let A := X \ M.verts.toFinset
  have sub : M.verts.toFinset ⊆ X := fun _ h => hin (Set.mem_toFinset.mp h)
  have size : M.verts.toFinset.card = 2*a := M.verts.ncard_eq_toFinset_card'.symm.trans hsize
  have remain : A.card + M.verts.toFinset.card = X.card := card_sdiff_add_card_eq_card sub
  obtain ⟨J,hJ,hj,conn,supp,r,hr,hrJ⟩ := connected_cut_matching_with_support G A Y
    (hXY.mono_left sdiff_subset) hb (by omega) hy hwide (fun x ha => rows x (mem_sdiff.mp ha).1)
  have dis : Disjoint M.verts J.verts := by
    apply Set.disjoint_left.mpr
    intro x hm hj
    rcases mem_union.mp (supp hj) with ha | hy
    · exact (mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr hm)
    · exact Finset.disjoint_left.mp hXY (hin hm) hy
  have hd : Disjoint M.support J.support := by rwa [hM.support_eq_verts,hJ.support_eq_verts]
  refine ⟨M ⊔ J,le_sup_left,hM.sup hJ hd,?_,?_⟩
  · rw [Subgraph.verts_sup,Set.ncard_union_eq dis,hsize,hj,Nat.mul_add]
  · have inside (x : V) (hm : x ∈ (M ⊔ J).verts) : G.Reachable x r := by
      rcases hm with h | h
      · obtain ⟨y,_,hxy,hry⟩ := common_neighbor G Y hwide (rows x (hin h)) (rows r (mem_sdiff.mp hr).1)
        exact hxy.reachable.trans hry.symm.reachable
      · exact conn x h r hrJ
    exact fun u hu v hv => (inside u hu).trans (inside v hv).symm

end Erdos556.ConnectedCuts
