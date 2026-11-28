import research.Erdos556.ConnectedCuts
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Tactic.Ring

open Finset SimpleGraph

namespace Erdos556.StrongEndpoints

variable {V : Type*} [DecidableEq V]

private def ends (e : V × V) : Finset V := {e.1,e.2}
private def used (F : Finset (V × V)) : Finset V := F.biUnion ends

private def Packing (G : SimpleGraph V) (C : Finset V) (F : Finset (V × V)) : Prop :=
  (∀ e ∈ F, e.1 ∈ C ∧ e.2 ∈ C ∧ G.Adj e.1 e.2) ∧ (F : Set (V × V)).PairwiseDisjoint ends

private theorem add_edge {G : SimpleGraph V} {C : Finset V} {F : Finset (V × V)}
    (h : Packing G C F) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (he : G.Adj x y)
    (xf : x ∉ used F) (yf : y ∉ used F) :
    Packing G C (insert (x,y) F) ∧ (insert (x,y) F).card = F.card + 1 := by
  classical
  have ds (p : V × V) (hp : p ∈ F) : Disjoint (ends (x,y)) (ends p) := by
    apply Finset.disjoint_left.mpr
    intro a ha hap
    have hu : a ∈ used F := mem_biUnion.mpr ⟨p,hp,hap⟩
    rcases (by simpa [ends] using ha : a = x ∨ a = y) with rfl | rfl
    · exact xf hu
    · exact yf hu
  have fresh : (x,y) ∉ F := fun hf => xf (mem_biUnion.mpr ⟨_,hf,by simp [ends]⟩)
  refine ⟨⟨?_,?_⟩,card_insert_of_notMem fresh⟩
  · intro e he'
    rcases mem_insert.mp he' with rfl | hf
    · exact ⟨hx,hy,he⟩
    · exact h.1 e hf
  · intro e he' f hf' hne
    rcases mem_insert.mp he' with rfl | he'
    · rcases mem_insert.mp hf' with rfl | hf'
      · exact (hne rfl).elim
      · exact ds f hf'
    · rcases mem_insert.mp hf' with rfl | hf'
      · exact (ds e he').symm
      · exact h.2 he' hf' hne

/-- In a maximum packing the uncovered vertices are independent. For each
matched edge at least one endpoint has at most one neighbor among them. -/
private theorem local_exchange {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset V}
    {F : Finset (V × V)} (h : Packing G C F)
    (maximal : ∀ F', Packing G C F' → F'.card ≤ F.card) :
    let W := C \ used F
    (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ e ∈ F,
      (W.filter (G.Adj e.1)).card ≤ 1 ∨ (W.filter (G.Adj e.2)).card ≤ 1 := by
  classical
  let W := C \ used F
  constructor
  · intro x hx y hy hxy
    obtain ⟨xc,xf⟩ := mem_sdiff.mp hx
    obtain ⟨yc,yf⟩ := mem_sdiff.mp hy
    obtain ⟨hv,hh⟩ := add_edge h xc yc hxy xf yf
    have := maximal _ hv
    omega
  · rintro ⟨x,y⟩ he
    by_contra! hn
    obtain ⟨a,ha,a',ha',haa⟩ := one_lt_card.mp hn.1
    obtain ⟨b,hb,_,_,_⟩ := one_lt_card.mp hn.2
    have pick : ∃ u ∈ W, G.Adj x u ∧ u ≠ b := by
      by_cases hab : a = b
      · exact ⟨a',(mem_filter.mp ha').1,(mem_filter.mp ha').2,hab ▸ haa.symm⟩
      · exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2,hab⟩
    obtain ⟨a,ha,hxa,hab⟩ := pick
    obtain ⟨hbW,hyb⟩ := mem_filter.mp hb
    obtain ⟨xc,yc,hxy⟩ := h.1 _ he
    let D := F.erase (x,y)
    have sub : D ⊆ F := erase_subset ..
    have hv : Packing G C D := ⟨fun e he => h.1 e (sub he),fun _ hp _ hq hne => h.2 (sub hp) (sub hq) hne⟩
    have fresh {v : V} (hv : v ∈ ends (x,y)) : v ∉ used D := by
      intro hu
      obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hu
      obtain ⟨hne,hp⟩ := mem_erase.mp hp
      exact Finset.disjoint_left.mp (h.2 he hp hne.symm) hv hvp
    have monot : used D ⊆ used F := fun v hv => by
      obtain ⟨p,hp,hvp⟩ := mem_biUnion.mp hv
      exact mem_biUnion.mpr ⟨p,sub hp,hvp⟩
    have xf := fresh (v := x) (by simp [ends])
    have yf := fresh (v := y) (by simp [ends])
    have au := (mem_sdiff.mp ha).2
    have bu := (mem_sdiff.mp hbW).2
    obtain ⟨h₁,n₁⟩ := add_edge hv xc (mem_sdiff.mp ha).1 hxa xf (fun hm => au (monot hm))
    have yu : y ∈ used F := mem_biUnion.mpr ⟨_,he,by simp [ends]⟩
    have xu : x ∈ used F := mem_biUnion.mpr ⟨_,he,by simp [ends]⟩
    have fy : y ∉ used (insert (x,a) D) := by
      simp [used,ends,hxy.ne.symm,show y ≠ a from fun h => au (h ▸ yu)] at yf ⊢
      exact yf
    have fb : b ∉ used (insert (x,a) D) := by
      have bd : b ∉ used D := fun hm => bu (monot hm)
      simpa [used,ends,show b ≠ x from fun h => bu (h ▸ xu),hab.symm] using bd
    obtain ⟨h₂,n₂⟩ := add_edge h₁ yc (mem_sdiff.mp hbW).1 hyb fy fb
    have n₀ : D.card+1 = F.card := card_erase_add_one he
    have := maximal _ h₂
    omega


private theorem packing_subgraph {G : SimpleGraph V} {C : Finset V} {F : Finset (V × V)}
    (valid : Packing G C F) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = ↑(used F) ∧ used F ⊆ C := by
  classical
  let edge := fun e : F => G.subgraphOfAdj (valid.1 e.val e.property).2.2
  have matchEdge (e : F) : (edge e).IsMatching := Subgraph.IsMatching.subgraphOfAdj _
  have vertsEdge (e : F) : (edge e).verts = (ends e.val : Set V) := by
    ext x; simp [edge,subgraphOfAdj_verts,ends]
  let M := ⨆ e : F, edge e
  have matchM : M.IsMatching := by
    apply Subgraph.IsMatching.iSup matchEdge
    intro i j hij
    rw [(matchEdge i).support_eq_verts,(matchEdge j).support_eq_verts,vertsEdge,vertsEdge]
    exact_mod_cast valid.2 i.property j.property (fun h => hij (Subtype.ext h))
  have vertsM : M.verts = ↑(used F) := by
    ext x
    simp [M,Subgraph.verts_iSup,vertsEdge,used]
  have sub : used F ⊆ C := by
    intro x hx
    obtain ⟨e,he,hm⟩ := mem_biUnion.mp hx
    rcases (by simpa [ends] using hm : x = e.1 ∨ x = e.2) with rfl | rfl
    · exact (valid.1 e he).1
    · exact (valid.1 e he).2.1
  exact ⟨M,matchM,vertsM,sub⟩

/-- Split a vertex set into the two ends of a maximum matching and the
unmatched set. We orient each edge toward a strong endpoint: it has at most
one neighbor among the unmatched vertices (GRSS, Lemma 8). -/
theorem strong_endpoints [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    ∃ (S T W : Finset V) (M : G.Subgraph), C = S ∪ T ∪ W ∧
      Disjoint S T ∧ Disjoint (S ∪ T) W ∧ S.card = T.card ∧
      M.IsMatching ∧ M.verts = ↑(S ∪ T) ∧ M.verts.ncard = 2*S.card ∧
      (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ x ∈ S, (W.filter (G.Adj x)).card ≤ 1 := by
  classical
  let pool := (univ : Finset (Finset (V × V))).filter (Packing G C)
  have empty : (∅ : Finset (V × V)) ∈ pool := by simp [pool,Packing]
  obtain ⟨F,hf,hmax⟩ := exists_max_image pool Finset.card ⟨_,empty⟩
  have valid := (mem_filter.mp hf).2
  let W := C \ used F
  obtain ⟨hW,strong⟩ := local_exchange valid (fun F' h => hmax F' (mem_filter.mpr ⟨mem_univ _,h⟩))
  let sel := fun e : V × V => if (W.filter (G.Adj e.1)).card ≤ 1 then e.1 else e.2
  let opp := fun e : V × V => if (W.filter (G.Adj e.1)).card ≤ 1 then e.2 else e.1
  have selmem (e : V × V) : sel e ∈ ends e := by dsimp [sel]; split <;> simp [ends]
  have oppmem (e : V × V) : opp e ∈ ends e := by dsimp [opp]; split <;> simp [ends]
  have inj (f : V × V → V) (h : ∀ e, f e ∈ ends e) : Set.InjOn f F := by
    intro e he p hp eq
    by_contra ne
    exact Finset.disjoint_left.mp (valid.2 he hp ne) (h e) (eq ▸ h p)
  let S := F.image sel
  let T := F.image opp
  have sk : S.card = F.card := card_image_of_injOn (inj sel selmem)
  have tk : T.card = F.card := card_image_of_injOn (inj opp oppmem)
  have dST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    rintro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp,eq⟩ := mem_image.mp hy
    by_cases han : e = p
    · subst p
      have hne := (valid.1 e he).2.2.ne
      dsimp [sel,opp] at eq
      split at eq <;> simp_all
    · exact Finset.disjoint_left.mp (valid.2 he hp han) (selmem e) (eq ▸ oppmem p)
  have usedEq : used F = S ∪ T := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,hm⟩ := mem_biUnion.mp hx
      have pair : x = sel e ∨ x = opp e := by
        rcases (by simpa [ends] using hm : x = e.1 ∨ x = e.2) with rfl | rfl <;>
          dsimp [sel,opp] <;> split <;> simp
      rcases pair with rfl | rfl
      · exact mem_union_left T (mem_image_of_mem _ he)
      · exact mem_union_right S (mem_image_of_mem _ he)
    · intro hx
      rcases mem_union.mp hx with hs | ht
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hs
        exact mem_biUnion.mpr ⟨e,he,selmem e⟩
      · obtain ⟨e,he,rfl⟩ := mem_image.mp ht
        exact mem_biUnion.mpr ⟨e,he,oppmem e⟩
  obtain ⟨M,matchM,vu,sub⟩ := packing_subgraph valid
  have vertsM : M.verts = ↑(S ∪ T) := by rwa [←usedEq]
  refine ⟨S,T,W,M,?_,dST,?_,sk.trans tk.symm,matchM,vertsM,?_,hW,?_⟩
  · rw [←usedEq]; exact (union_sdiff_of_subset sub).symm
  · rw [←usedEq]; exact disjoint_sdiff
  · rw [vertsM,Set.ncard_coe_finset,card_union_of_disjoint dST,sk,tk,two_mul]
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    dsimp [sel]; split
    · assumption
    · exact (strong e he).resolve_left (by assumption)

/-- The large-component branch when all connected matchings have fewer than k edges.
S and T have one vertex per edge of a largest matching, and W consists of the
unmatched vertices. -/
def IsSplit (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (k : ℕ)
    (S T W : Finset V) : Prop :=
    C = S ∪ T ∪ W ∧ Disjoint S T ∧ Disjoint (S ∪ T) W ∧
    S.card = T.card ∧ S.card < k ∧ C.card = 2*S.card + W.card ∧
    (∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) ∧ ∀ x ∈ S, (W.filter (G.Adj x)).card ≤ 1

def SparseSplit (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) (k : ℕ) : Prop :=
  ∃ S T W : Finset V, IsSplit G C k S T W

/-- Every component either supplies a matching of the required size in a
single component or admits the strong-endpoint decomposition. -/
theorem component_matching_or_split [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (k : ℕ) :
    (∃ M : G.Subgraph, M.IsMatching ∧ 2*k ≤ M.verts.ncard ∧
      ∀ x ∈ M.verts, ∀ y ∈ M.verts, G.Reachable x y) ∨
    SparseSplit G (ConnectedCuts.component G r) k := by
  let C := ConnectedCuts.component G r
  obtain ⟨S,T,W,M,hC,hst,hw,heq,hM,hv,hcard,ind,rows⟩ := strong_endpoints G C
  by_cases hs : k ≤ S.card
  · refine Or.inl ⟨M,hM,by omega,?_⟩
    have reach (x : V) (hx : x ∈ M.verts) : G.Reachable r x := by
      rw [hv] at hx
      exact (ConnectedCuts.mem_component G r x).mp (show x ∈ C from hC ▸ mem_union_left W hx)
    exact fun x hx y hy => (reach x hx).symm.trans (reach y hy)
  · refine Or.inr ⟨S,T,W,hC,hst,hw,heq,by omega,?_,ind,rows⟩
    change C.card = 2*S.card + W.card
    rw [hC,card_union_of_disjoint hw,card_union_of_disjoint hst,← heq,two_mul]


/-- A sufficiently edge-rich block contains an internal matching of the
specified size. Edges here are counted as ordered pairs. -/
theorem matching_in_block [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (a : ℕ) (edges : 4*(a-1)*X.card < (G.interedges X X).card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts ⊆ ↑X ∧ M.verts.ncard = 2*a := by
  classical
  let pool := (univ : Finset (V × V)).filter (fun e => e.1 ∈ X ∧ e.2 ∈ X ∧ G.Adj e.1 e.2)
  let packs := pool.powerset.filter (Packing G X)
  obtain ⟨F,hf,hmax⟩ := exists_max_image packs Finset.card (show packs.Nonempty from
    ⟨∅,by simp [packs,Packing]⟩)
  have hv := (mem_filter.mp hf).2
  have maximal (J : Finset (V × V)) (hp : Packing G X J) : J.card ≤ F.card := by
    apply hmax
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (fun e he => mem_filter.mpr ⟨mem_univ _,hp.1 e he⟩), hp⟩
  have free := (local_exchange hv maximal).1
  have used_count (F' : Finset (V × V)) (v : Packing G X F') : (used F').card = 2*F'.card := by
    rw [used,card_biUnion v.2]
    calc
      _ = ∑ _p ∈ F', (2:ℕ) := sum_congr rfl fun p hp => by simp [ends,(v.1 p hp).2.2.ne]
      _ = _ := by simp [Nat.mul_comm]
  have edge_cover : G.interedges X X ⊆ ((used F) ×ˢ X) ∪ (X ×ˢ (used F)) := by
    intro e he
    obtain ⟨hx,hy,adj⟩ := G.mem_interedges_iff.mp he
    by_cases h₁ : e.1 ∈ used F
    · exact mem_union_left _ (mem_product.mpr ⟨h₁,hy⟩)
    by_cases h₂ : e.2 ∈ used F
    · exact mem_union_right _ (mem_product.mpr ⟨hx,h₂⟩)
    exact (free _ (mem_sdiff.mpr ⟨hx,h₁⟩) _ (mem_sdiff.mpr ⟨hy,h₂⟩) adj).elim
  have ecount := (card_le_card edge_cover).trans (card_union_le _ _)
  rw [card_product,card_product,used_count F hv] at ecount
  have enough : a ≤ F.card := by
    by_contra! h
    have l : F.card ≤ a-1 := by omega
    have upper : (2*F.card)*X.card + X.card*(2*F.card) ≤ 4*(a-1)*X.card := by
      calc
        _ = 4*F.card*X.card := by ring
        _ ≤ _ := by gcongr
    exact (not_lt_of_ge (ecount.trans upper)) edges
  obtain ⟨J,hJF,hJ⟩ := exists_subset_card_eq enough
  have valid : Packing G X J := ⟨fun e he => hv.1 e (hJF he),fun _ he _ hf hne => hv.2 (hJF he) (hJF hf) hne⟩
  obtain ⟨M,hM,hvM,hin⟩ := packing_subgraph valid
  exact ⟨M,hM,fun x hx => hin (by rwa [hvM] at hx),by rw [hvM,Set.ncard_coe_finset,used_count J valid,hJ]⟩

/-- If one colour is dense inside X as well as across X,Y, a matching
entirely within X can be extended across the cut to the target size.
Contrapositively this bounds the internal density of the cross colour. -/
theorem matching_from_internal_density [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (hXY : Disjoint X Y) {a b d : ℕ} (hb : 0 < b)
    (hx : 2*a+b ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (rows : ∀ x ∈ X, (Y.filter fun y => ¬G.Adj x y).card ≤ d)
    (edges : 4*(a-1)*X.card < (G.interedges X X).card) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, G.Reachable u v := by
  obtain ⟨M,hM,hin,hn⟩ := matching_in_block G X a edges
  obtain ⟨N,_,hN,hn',hc⟩ := ConnectedCuts.extend_internal_matching G X Y hXY M hM hin hn hb hx hy hwide rows
  exact ⟨N,hN,hn',hc⟩


/-- Internal ordered-edge bound for an exclusively coloured cut, allowing
arbitrary concentration of the missing ordered pairs before cleaning X. -/
theorem matching_from_exclusive_density [Fintype V] (R : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (R i).Adj] (E : Finset (V × V)) (i : Fin 3)
    (cover : ∀ x y : V, x ≠ y → (x,y) ∉ E → ∃ j, (R j).Adj x y)
    (X Y : Finset V) (hXY : Disjoint X Y) (hex : ConnectedCuts.exclusive R i X Y)
    {a b d : ℕ} (hE : E.card < (d+1)*(d+1)) (hb : 0 < b)
    (hx : 2*a+b+d ≤ X.card) (hy : b+d ≤ Y.card) (hwide : 2*d < Y.card)
    (edges : (4*(a-1)+2*d)*X.card < ((R i).interedges X X).card) :
    ∃ N : (R i).Subgraph, N.IsMatching ∧ N.verts.ncard = 2*(a+b) ∧
      ∀ u ∈ N.verts, ∀ v ∈ N.verts, (R i).Reachable u v := by
  classical
  let G := R i
  let S := X.filter fun x => (Y.filter fun y => ¬G.Adj x y).card ≤ d
  have sub : S ⊆ X := filter_subset ..
  have cross (x) (hx : x ∈ X) (y) (hy : y ∈ Y) (hxy : (x,y) ∉ E) : G.Adj x y := by
    obtain ⟨j,hj⟩ := cover x y (hXY.forall_ne_finset hx hy) hxy
    change (R i).Adj x y
    exact hex x hx y hy j hj ▸ hj
  have loss := ConnectedCuts.cut_deficit G X Y E cross
  have dx : d ≤ X.card := by omega
  have good : X.card - d ≤ S.card := by
    apply ConnectedCuts.many_good G X Y (Nat.sub_le ..)
    have eq : X.card - (X.card - d) = d := by omega
    rw [eq]
    exact loss.trans_lt hE
  have cut := card_sdiff_add_card_eq_card sub
  let bad := X \ S
  have badSize : bad.card ≤ d := by change (X \ S).card ≤ d; omega
  have incl : G.interedges X X ⊆ G.interedges S S ∪ ((bad ×ˢ X) ∪ (X ×ˢ bad)) := by
    intro z hz
    obtain ⟨lx,rx,had⟩ := G.mem_interedges_iff.mp hz
    by_cases l : z.1 ∈ S
    · by_cases r : z.2 ∈ S
      · exact mem_union_left _ (G.mem_interedges_iff.mpr ⟨l,r,had⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨lx,mem_sdiff.mpr ⟨rx,r⟩⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_sdiff.mpr ⟨lx,l⟩,rx⟩))
  have edgeLoss : (G.interedges X X).card ≤ (G.interedges S S).card + 2*d*X.card := by
    calc
      _ ≤ _ := card_le_card incl
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (card_union_le _ _) _
      _ = (G.interedges S S).card + 2*bad.card*X.card := by rw [card_product,card_product]; ring
      _ ≤ _ := by gcongr
  have eS : 4*(a-1)*S.card < (G.interedges S S).card := by
    have h := edges
    change (4*(a-1)+2*d)*X.card < (G.interedges X X).card at h
    rw [Nat.add_mul] at h
    have lt : 4*(a-1)*X.card < (G.interedges S S).card := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_le_card sub)) lt
  exact matching_from_internal_density G S Y (hXY.mono_left sub) hb (by omega) hy hwide
    (fun _ hs => (mem_filter.mp hs).2) eS

end Erdos556.StrongEndpoints
