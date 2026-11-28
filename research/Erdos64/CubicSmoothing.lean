import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Data.Finset.Card
import research.Erdos64.EdgeContraction
import research.Erdos64.TrianglePacking

/-!
# Deleting an edge and suppressing its two ends in a cubic graph

Formalization by @bmander. Delete a,b and join their two other neighbours on
each side. When the original cubic graph has neither triangles nor four-cycles,
the smaller graph is again simple, triangle-free and cubic. The assumption
of no dyadic cycle supplies four-cycle freeness where needed.

Every simple n-cycle downstairs lifts in the original graph with ab deleted.
The length is n, n+1, or n+2 according as zero, one, or two of the deleted
vertices are restored. The exact support is part of the conclusion.
For bipartite inputs and even n, only n and n+2 are possible. In particular
both replacement edges meet every dyadic cycle downstairs in a bipartite cubic
counterexample, without any minimality assumption. Two edge-disjoint dyadic
cycles downstairs suffice to solve the original instance.
-/

section
open SimpleGraph Finset
namespace Erdos64.CubicSmoothing
open EdgeContraction
universe u
variable {V : Type u} {G : SimpleGraph V}

def TriangleFree (G : SimpleGraph V) := ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → ¬G.Adj z x

def Keep (a b : V) := {x : V // x≠a ∧ x≠b}

/-- Delete adjacent a,b and join the two surviving neighbours on each side. -/
def smooth (G : SimpleGraph V) (a b : V) : SimpleGraph (Keep a b) where
  Adj x y := x≠y ∧ (G.Adj x.val y.val ∨ (G.Adj a x.val ∧ G.Adj a y.val) ∨
    (G.Adj b x.val ∧ G.Adj b y.val))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm)
    (fun e => Or.inr (e.imp And.symm And.symm))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- There are precisely two neighbours besides the prescribed one.
theorem ports [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b) (deg : G.degree a=3) :
    ∃ p q : V, p≠q ∧ p≠b ∧ q≠b ∧ G.Adj a p ∧ G.Adj a q ∧
      ∀ x, G.Adj a x → x≠b → x=p ∨ x=q := by
  classical
  let s := (G.neighborFinset a).erase b
  have size : s.card=2 := by
    simp [s,card_erase_of_mem ((G.mem_neighborFinset ..).mpr ab),deg]
  obtain ⟨p,q,pq,h⟩ := card_eq_two.mp size
  have hp : p∈s := by simp [h]
  have hq : q∈s := by simp [h]
  obtain ⟨pb,pa⟩ := mem_erase.mp hp
  obtain ⟨qb,qa⟩ := mem_erase.mp hq
  refine ⟨p,q,pq,pb,qb,(G.mem_neighborFinset ..).mp pa,(G.mem_neighborFinset ..).mp qa,?_⟩
  intro x ax xb
  have hx : x∈s := mem_erase.mpr ⟨xb,(G.mem_neighborFinset ..).mpr ax⟩
  simpa [h] using hx

theorem smooth_triangleFree [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (tri : TriangleFree G) (bad : ¬HasDyadic G) :
    TriangleFree (smooth G a b) := by
  intro x y z xy yz zx
  have sides (t : Keep a b) : G.Adj a t.val → ¬G.Adj b t.val := fun at' bt => tri ab bt at'.symm
  have noThree {r s : V} (rs : G.Adj r s) (xs : x.val≠s) (ys : y.val≠s) (zs : z.val≠s)
      (rx : G.Adj r x.val) (ry : G.Adj r y.val) (rz : G.Adj r z.val) : False := by
    obtain ⟨p,q,_,_,_,_,_,all⟩ := ports rs (cubic r)
    have ne₁ : x.val≠y.val := fun e => xy.1 (Subtype.ext e)
    have ne₂ : y.val≠z.val := fun e => yz.1 (Subtype.ext e)
    have ne₃ : z.val≠x.val := fun e => zx.1 (Subtype.ext e)
    rcases all _ rx xs with u|u <;> rcases all _ ry ys with v|v <;> rcases all _ rz zs with w|w <;> grind
  have one {r : V} {i j k : Keep a b} (kr : k.val≠r) (ij : i≠j)
      (ri : G.Adj r i.val) (rj : G.Adj r j.val) (jk : G.Adj j.val k.val) (ki : G.Adj k.val i.val) : False :=
    bad (square ri ki.symm jk.symm rj.symm (fun e => ij (Subtype.ext e)) kr)
  have allA := noThree ab x.property.2 y.property.2 z.property.2
  have allB := noThree ab.symm x.property.1 y.property.1 z.property.1
  have once {i j k : Keep a b} (ij : i≠j) (edge : (G.Adj a i.val ∧ G.Adj a j.val) ∨ (G.Adj b i.val ∧ G.Adj b j.val))
      (jk : G.Adj j.val k.val) (ki : G.Adj k.val i.val) : False := by
    rcases edge with e|e
    · exact one k.property.1 ij e.1 e.2 jk ki
    · exact one k.property.2 ij e.1 e.2 jk ki
  rcases xy.2 with h|h <;> rcases yz.2 with i|i <;> rcases zx.2 with j|j
  · exact tri h i j
  · exact once zx.1 j h i
  · exact once yz.1 i j h
  · rcases i with i|i <;> rcases j with j|j <;> grind
  · exact once xy.1 h i j
  · rcases h with h|h <;> rcases j with j|j <;> grind
  · rcases h with h|h <;> rcases i with i|i <;> grind
  · rcases h with h|h <;> rcases i with i|i <;> rcases j with j|j <;> grind

theorem smooth_degree [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (tri : TriangleFree G) [Fintype (Keep a b)]
    [DecidableRel (smooth G a b).Adj] (x : Keep a b) : (smooth G a b).degree x=3 := by
  classical
  let S := smooth G a b
  let emb : Keep a b ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have side {r s : V} (rs : G.Adj r s) (rx : G.Adj r x.val)
      (xs : x.val≠s)
      (rule : ∀ y : Keep a b, S.Adj x y ↔ x≠y ∧
        (G.Adj x.val y.val ∨ (G.Adj r x.val ∧ G.Adj r y.val) ∨ (G.Adj s x.val ∧ G.Adj s y.val)))
      (props : ∀ y : Keep a b, y.val≠r ∧ y.val≠s)
      (keep : ∀ v, v≠r → v≠s → v≠a ∧ v≠b) : S.degree x=3 := by
    obtain ⟨p,q,pq,ps,qs,rp,rq,all⟩ := ports rs (cubic r)
    obtain ⟨z,rz,zx,zs,unique⟩ : ∃ z, G.Adj r z ∧ z≠x.val ∧ z≠s ∧
        ∀ t, G.Adj r t → t≠s → t≠x.val → t=z := by
      rcases all _ rx xs with xp|xq
      · exact ⟨q,rq,fun e => pq (xp ▸ e.symm),qs,fun t rt ts tx => (all t rt ts).resolve_left (xp ▸ tx)⟩
      · exact ⟨p,rp,fun e => pq (xq ▸ e),ps,fun t rt ts tx => (all t rt ts).resolve_right (xq ▸ tx)⟩
    have notOld : ¬G.Adj x.val z := fun e => tri rx e rz.symm
    have notOther : ¬G.Adj s x.val := fun e => tri rs e rx.symm
    have rows : (S.neighborFinset x).map emb = insert z ((G.neighborFinset x.val).erase r) := by
      ext t
      rw [mem_map,mem_insert,mem_erase,G.mem_neighborFinset]
      constructor
      · rintro ⟨y,hy,rfl⟩
        have h := (rule y).mp ((S.mem_neighborFinset ..).mp hy)
        have py := props y
        rcases h.2 with e|⟨_,e⟩|⟨e,_⟩
        · exact Or.inr ⟨py.1,e⟩
        · exact Or.inl (unique _ e py.2 (fun eq => h.1 (Subtype.ext eq.symm)))
        · exact (notOther e).elim
      · rintro (e|⟨tr,xt⟩)
        · subst t
          let y : Keep a b := ⟨z,keep z rz.ne.symm zs⟩
          exact ⟨y,(S.mem_neighborFinset ..).mpr ((rule y).mpr
            ⟨fun e => zx (congrArg Subtype.val e).symm,Or.inr (Or.inl ⟨rx,rz⟩)⟩),rfl⟩
        · have ts : t≠s := fun e => notOther (e ▸ xt.symm)
          let y : Keep a b := ⟨t,keep t tr ts⟩
          exact ⟨y,(S.mem_neighborFinset ..).mpr ((rule y).mpr ⟨fun e => xt.ne (congrArg Subtype.val e),Or.inl xt⟩),rfl⟩
    have fresh : z∉(G.neighborFinset x.val).erase r := fun h => notOld ((G.mem_neighborFinset ..).mp (mem_of_mem_erase h))
    have card := congrArg Finset.card rows
    rw [card_map,card_neighborFinset_eq_degree,card_insert_of_notMem fresh,
      card_erase_of_mem ((G.mem_neighborFinset ..).mpr rx.symm),card_neighborFinset_eq_degree,cubic] at card
    exact card
  by_cases ax : G.Adj a x.val
  · exact side ab ax x.property.2 (fun _ => Iff.rfl) (fun y => y.property) (fun _ p q => ⟨p,q⟩)
  by_cases bx : G.Adj b x.val
  · apply side ab.symm bx x.property.1 (fun _ => ?_) (fun y => y.property.symm) (fun _ p q => ⟨q,p⟩)
    change (_ ∧ (_ ∨ _ ∨ _)) ↔ _
    tauto
  have rows : (S.neighborFinset x).map emb=G.neighborFinset x.val := by
    ext t
    rw [mem_map,G.mem_neighborFinset]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have h := ((S.mem_neighborFinset ..).mp hy).2
      exact h.elim id (fun e => e.elim (fun e => (ax e.1).elim) (fun e => (bx e.1).elim))
    · intro xt
      let y : Keep a b := ⟨t,fun e => ax (e ▸ xt.symm),fun e => bx (e ▸ xt.symm)⟩
      exact ⟨y,(S.mem_neighborFinset ..).mpr ⟨fun e => xt.ne (congrArg Subtype.val e),Or.inl xt⟩,rfl⟩
  have card := congrArg Finset.card rows
  simpa [cubic] using card

end Erdos64.CubicSmoothing
end

section
open SimpleGraph
namespace Erdos64.CubicSmoothing
open EdgeContraction
open TriangleQuotient (advance cycle_adj_any)
universe u
variable {V : Type u} {G H : SimpleGraph V}

/-- Read a closed simple chain as a copy, retaining its vertex map. -/
def closedCopy {s : ℕ} (p : Chain G s) (hs : 2≤s) (close : G.Adj (p.v (Fin.last s)) (p.v 0)) :
    (cycleGraph (s+1)).Copy G where
  toHom := ⟨p.v,by
    have steps (i : Fin (s+1)) : G.Adj (p.v i) (p.v (i+1)) := by
      by_cases last : i.val=s
      · have hi : i=Fin.last s := Fin.ext last
        have endEq : i+1=0 := Fin.ext (by rw [advance]; simp [last])
        rw [endEq,hi]; exact close
      · let j : Fin s := ⟨i.val,by omega⟩
        have next : j.succ=i+1 := Fin.ext (by rw [advance]; simp [j,show i.val+1<s+1 by omega])
        exact next ▸ p.adj j
    intro i j adj
    rcases (cycle_adj_any (by omega)).mp adj with e|e
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      exact eq ▸ (steps j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      exact eq ▸ steps i⟩
  injective' := p.v.injective

/-- Replace a possible occurrence of one marked edge by its two-edge path.
All old cycle vertices survive and the new middle vertex is the only addition. -/
theorem repair_witness {n : ℕ} (hn : 3≤n) (f : (cycleGraph n).Copy H)
    {a b z : V} (za : G.Adj z a) (zb : G.Adj z b) (fresh : z∉Set.range f)
    (edges : ∀ {x y}, H.Adj x y → G.Adj x y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)) :
    (∃ g : (cycleGraph n).Copy G, Set.range g=Set.range f) ∨
    ((∃ g : (cycleGraph (n+1)).Copy G, Set.range g=insert z (Set.range f)) ∧
      ∃ i j, (cycleGraph n).Adj i j ∧ ((f i=a ∧ f j=b) ∨ (f i=b ∧ f j=a))) := by
  classical
  obtain ⟨s,rfl⟩ : ∃ s, n=s+3 := ⟨n-3,by omega⟩
  have step (i : Fin (s+3)) : H.Adj (f i) (f (i+1)) := by
    apply f.toHom.map_adj
    apply cycleGraph_adj.mpr
    right
    abel
  by_cases ok : ∀ i, G.Adj (f i) (f (i+1))
  · left
    refine ⟨⟨⟨f,?_⟩,f.injective⟩,rfl⟩
    intro i j adj
    rcases cycleGraph_adj.mp adj with e|e
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      exact eq ▸ (ok j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp e
      exact eq ▸ ok i
  push Not at ok
  obtain ⟨j,missing⟩ := ok
  have marked := (edges (step j)).resolve_left missing
  let g : Fin (s+3) ↪ V := ⟨fun i => f (i+(j+1)),fun _ _ e => add_right_cancel (f.injective e)⟩
  have head : g 0=f (j+1) := by change f (0+(j+1))=_; rw [zero_add]
  have endEq : Fin.last (s+2)+1=0 := Fin.ext (by rw [advance]; simp)
  have tail : g (Fin.last (s+2))=f j := by
    change f (_+(j+1))=f j
    congr 1
    calc
      _ = (Fin.last (s+2)+1)+j := by abel
      _ = _ := by rw [endEq,zero_add]
  have grange : Set.range g=Set.range f := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i+(j+1),rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i-(j+1),by change f ((i-(j+1))+(j+1))=f i; rw [sub_add_cancel]⟩
  have gstep (i : Fin (s+2)) : G.Adj (g i.castSucc) (g i.succ) := by
    have next : (i.castSucc : Fin (s+3))+1=i.succ := Fin.ext (by rw [advance]; simp [show i.val+1<s+3 by omega])
    have step' : H.Adj (g i.castSucc) (g i.succ) := by
      apply f.toHom.map_adj
      apply cycleGraph_adj.mpr
      right
      rw [←next]; abel
    rcases edges step' with adj|special
    · exact adj
    have once : (g i.castSucc=g 0 ∧ g i.succ=g (Fin.last (s+2))) ∨
        (g i.castSucc=g (Fin.last (s+2)) ∧ g i.succ=g 0) := by
      rw [head,tail]; grind
    rcases once with ⟨p,q⟩|⟨p,_⟩
    · have x := congrArg Fin.val (g.injective p)
      have y := congrArg Fin.val (g.injective q)
      simp only [Fin.val_castSucc,Fin.val_zero,Fin.val_succ,Fin.val_last] at x y
      omega
    · exact False.elim (Fin.castSucc_ne_last i (g.injective p))
  let row : Chain G (s+2) := ⟨g,gstep⟩
  have hz : z∉Set.range row.v := grange ▸ fresh
  have leftEdge : G.Adj z (row.v 0) := by change G.Adj z (g 0); rw [head]; grind
  have rightEdge : G.Adj (row.v (Fin.last _)) z := by
    change G.Adj (g (Fin.last (s+2))) z; rw [tail]; rcases marked with e|e <;> rw [e.1] <;> first | exact za.symm | exact zb.symm
  let p := row.prepend z hz leftEdge
  have close : G.Adj (p.v (Fin.last (s+3))) (p.v 0) := by simpa [p,Chain.prepend] using rightEdge
  have cycleStep : (cycleGraph (s+3)).Adj j (j+1) := by apply cycleGraph_adj.mpr; right; abel
  refine Or.inr ⟨⟨closedCopy p (by omega) close,?_⟩,j,j+1,cycleStep,marked⟩
  change Set.range p.v=_
  simp only [p,Chain.prepend,Fin.Embedding.coe_cons,Fin.range_cons]
  rw [show row.v=g from rfl,grange]

theorem repair {n : ℕ} (hn : 3≤n) (f : (cycleGraph n).Copy H)
    {a b z : V} (za : G.Adj z a) (zb : G.Adj z b) (fresh : z∉Set.range f)
    (edges : ∀ {x y}, H.Adj x y → G.Adj x y ∨ (x=a ∧ y=b) ∨ (x=b ∧ y=a)) :
    (∃ g : (cycleGraph n).Copy G, Set.range g=Set.range f) ∨
    (∃ g : (cycleGraph (n+1)).Copy G, Set.range g=insert z (Set.range f)) :=
  (repair_witness hn f za zb fresh edges).imp_right And.left

end Erdos64.CubicSmoothing
end

section
open SimpleGraph
open scoped Sym2
namespace Erdos64.CubicSmoothing
open EdgeContraction
universe u
variable {V : Type u} {G : SimpleGraph V}

def On (J : SimpleGraph V) (n : ℕ) (X : Set V) := ∃ f : (cycleGraph n).Copy J, Set.range f=X

def Uses {a b : V} {n : ℕ} (f : (cycleGraph n).Copy (smooth G a b)) (v : V) :=
  ∃ i j, (cycleGraph n).Adj i j ∧ G.Adj v (f i).val ∧ G.Adj v (f j).val

/-- An exact lift, with the support recording which of the two marked edges
were used. All lifted cycles avoid the deleted edge ab. -/
theorem lift_left_marked [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) {n : ℕ} (hn : 3≤n) (f : (cycleGraph n).Copy (smooth G a b)) :
    let X := Set.range (fun i => (f i).val)
    let D := G.deleteEdges {s(a,b)}
    On D n X ∨ (On D (n+1) (insert a X) ∧ Uses f a) ∨ On D (n+1) (insert b X) ∨
      (On D (n+2) (insert b (insert a X)) ∧ Uses f a) := by
  classical
  dsimp only
  let X := Set.range (fun i => (f i).val)
  let D := G.deleteEdges {s(a,b)}
  obtain ⟨p,q,pq,pb,qb,ap,aq,left⟩ := ports ab (cubic a)
  obtain ⟨r,s',rs,ra,sa,br,bs,right⟩ := ports ab.symm (cubic b)
  let J := D ⊔ SimpleGraph.edge r s'
  let L := J ⊔ SimpleGraph.edge p q
  have retain {x y : V} (xy : G.Adj x y) (ex : ¬(x=a ∧ y=b ∨ x=b ∧ y=a)) : D.Adj x y := by
    rw [show D=G.deleteEdges {s(a,b)} from rfl,deleteEdges_adj]
    exact ⟨xy,fun h => ex (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h))⟩
  have dap : D.Adj a p := retain ap (by grind)
  have daq : D.Adj a q := retain aq (by grind)
  have dbr : D.Adj b r := retain br (by grind)
  have dbs : D.Adj b s' := retain bs (by grind)
  have matchPort {x y c d : V} (xp : x=c ∨ x=d) (yp : y=c ∨ y=d) (ne : x≠y) :
      (SimpleGraph.edge c d).Adj x y := (edge_adj ..).mpr ⟨by grind,ne⟩
  let g : (cycleGraph n).Copy L := ⟨⟨fun i => (f i).val,by
    intro i j e
    have h := f.toHom.map_adj e
    have ne : (f i).val ≠ (f j).val := fun eq => h.1 (Subtype.ext eq)
    rcases h.2 with adj|⟨ai,aj⟩|⟨bi,bj⟩
    · exact Or.inl (Or.inl (retain adj (by have hx := (f i).property; grind)))
    · exact Or.inr (matchPort (left _ ai (f i).property.2) (left _ aj (f j).property.2) ne)
    · exact Or.inl (Or.inr (matchPort (right _ bi (f i).property.1) (right _ bj (f j).property.1) ne))⟩,
      Subtype.val_injective.comp f.injective⟩
  have bX : b∉X := fun ⟨i,h⟩ => (f i).property.2 h
  have aX : a∉Set.range g := fun ⟨i,h⟩ => (f i).property.1 h
  have fixB {m : ℕ} {Y : Set V} (nm : 3≤m) (h : On J m Y) (by' : b∉Y) :
      On D m Y ∨ On D (m+1) (insert b Y) := by
    obtain ⟨c,rfl⟩ := h
    apply repair nm c dbr dbs by'
    intro x y e
    exact e.imp_right (fun edge => ((edge_adj ..).mp edge).1)
  have casesA := repair_witness (G:=J) hn g (a:=p) (b:=q) (z:=a) (Or.inl dap) (Or.inl daq) aX
    (fun {x y} (e : L.Adj x y) => e.imp_right (fun edge => ((edge_adj ..).mp edge).1))
  rcases casesA with skip|⟨take,i,j,ij,marked⟩
  · rcases fixB hn skip bX with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
  · have used : Uses f a := by
      refine ⟨i,j,ij,?_⟩
      change ((f i).val=p ∧ (f j).val=q) ∨ ((f i).val=q ∧ (f j).val=p) at marked
      grind
    rcases fixB (Y:=insert a X) (by omega) take (by simpa [ab.ne.symm] using bX) with h|h
    · exact Or.inr (Or.inl ⟨h,used⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h,used⟩))

theorem lift_smoothing [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) {n : ℕ} (hn : 3≤n) (f : (cycleGraph n).Copy (smooth G a b)) :
    let X := Set.range (fun i => (f i).val)
    let D := G.deleteEdges {s(a,b)}
    On D n X ∨ On D (n+1) (insert a X) ∨ On D (n+1) (insert b X) ∨ On D (n+2) (insert b (insert a X)) := by
  rcases lift_left_marked ab cubic hn f with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h.1))

theorem no_odd_lift {a b : V} {n : ℕ} (color : G.Coloring Bool) (hn : 3≤n)
    (even : Even n) {X : Set V} (h : On (G.deleteEdges {s(a,b)}) (n+1) X) : False := by
  obtain ⟨c,_⟩ := h
  obtain ⟨v,p,_,hl⟩ := (cycleGraph_isContained_iff (by omega)).mp ⟨c⟩
  let q := p.mapLe (G.deleteEdges_le {s(a,b)})
  have ev : Even q.length := (color.even_length_iff_congr q).mpr Iff.rfl
  have le : q.length=n+1 := by simpa [q] using hl
  obtain ⟨i,hi⟩ := even
  obtain ⟨j,hj⟩ := ev
  omega

/-- For bipartite inputs, an even cycle in the smoothed graph uses either no
new middle vertices or both. -/
theorem bipartite_lift [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (color : G.Coloring Bool) {n : ℕ} (hn : 3≤n) (even : Even n)
    (f : (cycleGraph n).Copy (smooth G a b)) :
    let X := Set.range (fun i => (f i).val)
    let D := G.deleteEdges {s(a,b)}
    On D n X ∨ On D (n+2) (insert b (insert a X)) := by
  rcases lift_smoothing ab cubic hn f with h|h|h|h
  · exact Or.inl h
  · exact (no_odd_lift color hn even h).elim
  · exact (no_odd_lift color hn even h).elim
  · exact Or.inr h

end Erdos64.CubicSmoothing
end

section
open SimpleGraph Finset
open scoped Sym2
namespace Erdos64.CubicSmoothing
open EdgeContraction
universe u
variable {V : Type u} {G : SimpleGraph V}

theorem keep_card [Fintype V] {a b : V} (ne : a≠b) [fk : Fintype (Keep a b)] :
    Fintype.card (Keep a b)+2=Fintype.card V := by
  classical
  let removed : Finset V := {a,b}
  have size : removed.card=2 := by simp [removed,ne]
  have cnt : Fintype.card (Keep a b)=removedᶜ.card :=
    @Fintype.card_of_subtype V (fun x => x≠a ∧ x≠b) removedᶜ (fun x => by simp [removed]) fk
  have le := Finset.card_le_univ removed
  rw [cnt,Finset.card_compl,size]
  rw [size] at le
  omega

/-- Minimality is needed only among smaller triangle-free cubic graphs. -/
def Smaller (V : Type u) [Fintype V] := ∀ (W : Type u) (Q : SimpleGraph W)
    [Fintype W] [DecidableRel Q.Adj], Fintype.card W<Fintype.card V → Nonempty W →
    TriangleFree Q → (∀ w, Q.degree w=3) → HasDyadic Q

theorem smaller_cycle [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (tri : TriangleFree G) (bad : ¬HasDyadic G)
    (smaller : Smaller V) :
    ∃ k : ℕ, 2≤k ∧ Nonempty ((cycleGraph (2^k)).Copy (smooth G a b)) := by
  classical
  let W := Keep a b
  let : Fintype W := Fintype.ofFinite {x : V // x≠a ∧ x≠b}
  obtain ⟨p,_,_,pb,_,ap,_,_⟩ := ports ab (cubic a)
  have nonempty : Nonempty W := ⟨⟨p,ap.ne.symm,pb⟩⟩
  have card : Fintype.card W+2=Fintype.card V := keep_card ab.ne
  obtain ⟨k,x,c,hk,hc,le⟩ := smaller W (smooth G a b) (by omega) nonempty
    (smooth_triangleFree ab cubic tri bad) (smooth_degree ab cubic tri)
  have hn : 3≤2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  exact ⟨k,hk,(cycleGraph_isContained_iff hn).mpr ⟨x,c,hc,le⟩⟩

theorem reject_same {a b : V} {k : ℕ} (hk : 2≤k) (bad : ¬HasDyadic G)
    {X : Set V} : ¬On (G.deleteEdges {s(a,b)}) (2^k) X := by
  rintro ⟨g,_⟩
  have hn : 3≤2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  obtain ⟨x,p,hp,le⟩ := (cycleGraph_isContained_iff hn).mp ⟨g⟩
  let sub := G.deleteEdges_le {s(a,b)}
  exact bad ⟨k,x,p.mapLe sub,hk,hp.mapLe sub,by simpa using le⟩

theorem minimal_edge [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (tri : TriangleFree G) (bad : ¬HasDyadic G)
    (smaller : Smaller V) : ∃ (k : ℕ) (X : Set V), 2≤k ∧ a∉X ∧ b∉X ∧
      (On (G.deleteEdges {s(a,b)}) (2^k+1) (insert a X) ∨
       On (G.deleteEdges {s(a,b)}) (2^k+1) (insert b X) ∨
       On (G.deleteEdges {s(a,b)}) (2^k+2) (insert b (insert a X))) := by
  obtain ⟨k,hk,⟨f⟩⟩ := smaller_cycle ab cubic tri bad smaller
  have hn : 3≤2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  refine ⟨k,Set.range (fun i => (f i).val),hk,fun ⟨i,e⟩ => (f i).property.1 e,fun ⟨i,e⟩ => (f i).property.2 e,?_⟩
  exact (lift_smoothing ab cubic hn f).resolve_left (reject_same hk bad)

/-- If a smallest triangle-free cubic counterexample is bipartite, every edge
is a chord of a cycle of length 2^k+2. The smoothed graph itself need not
be bipartite. -/
theorem minimal_bipartite_chord [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (tri : TriangleFree G) (color : G.Coloring Bool)
    (bad : ¬HasDyadic G) (smaller : Smaller V) :
    ∃ (k : ℕ) (f : (cycleGraph (2^k+2)).Copy (G.deleteEdges {s(a,b)})),
      2≤k ∧ a∈Set.range f ∧ b∈Set.range f := by
  obtain ⟨k,hk,⟨f⟩⟩ := smaller_cycle ab cubic tri bad smaller
  have hn : 3≤2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  have even : Even (2^k) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  obtain ⟨c,hc⟩ := (bipartite_lift ab cubic color hn even f).resolve_left (reject_same hk bad)
  exact ⟨k,c,hk,by simp [hc],by simp [hc]⟩

end Erdos64.CubicSmoothing
end

section
open SimpleGraph
namespace Erdos64.CubicSmoothing
open EdgeContraction
universe u
variable {V : Type u} {G : SimpleGraph V}

private theorem required_left [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (color : G.Coloring Bool) (bad : ¬HasDyadic G)
    {k : ℕ} (hk : 2≤k) (f : (cycleGraph (2^k)).Copy (smooth G a b)) : Uses f a := by
  have hn : 3≤2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  have even : Even (2^k) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  rcases lift_left_marked ab cubic hn f with h|h|h|h
  · exact (reject_same hk bad h).elim
  · exact h.2
  · exact (no_odd_lift color hn even h).elim
  · exact h.2

/-- For any bipartite cubic counterexample, every dyadic cycle in the
smoothed graph must use both replacement edges. No minimality is assumed. -/
theorem required_both [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (color : G.Coloring Bool) (bad : ¬HasDyadic G)
    {k : ℕ} (hk : 2≤k) (f : (cycleGraph (2^k)).Copy (smooth G a b)) : Uses f a ∧ Uses f b := by
  refine ⟨required_left ab cubic color bad hk f,?_⟩
  let flip (x : Keep a b) : Keep b a := ⟨x.val,x.property.symm⟩
  let g : (cycleGraph (2^k)).Copy (smooth G b a) := ⟨⟨fun i => flip (f i),by
    intro i j e
    have h := f.toHom.map_adj e
    refine ⟨fun eq => h.1 (Subtype.ext (congrArg (fun t : Keep b a => t.val) eq)),?_⟩
    exact h.2.imp_right Or.symm⟩,fun _ _ eq => f.injective (Subtype.ext (congrArg (fun t : Keep b a => t.val) eq))⟩
  exact required_left ab.symm cubic color bad hk g

/-- Two edge-disjoint dyadic cycles after smoothing suffice for an actual
dyadic cycle in the original bipartite cubic graph. The exponents may differ. -/
theorem of_disjoint_parent_cycles [Fintype V] [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (cubic : ∀ x, G.degree x=3) (color : G.Coloring Bool) {k l : ℕ} (hk : 2≤k) (hl : 2≤l)
    (f : (cycleGraph (2^k)).Copy (smooth G a b)) (g : (cycleGraph (2^l)).Copy (smooth G a b))
    (dis : ∀ i j x y, (cycleGraph (2^k)).Adj i j → (cycleGraph (2^l)).Adj x y →
      ¬ ((f i=g x ∧ f j=g y) ∨ (f i=g y ∧ f j=g x))) : HasDyadic G := by
  by_contra bad
  obtain ⟨p,q,_,_,_,_,_,all⟩ := ports ab (cubic a)
  obtain ⟨i,j,ij,ai,aj⟩ := (required_both ab cubic color bad hk f).1
  obtain ⟨x,y,xy,ax,ay⟩ := (required_both ab cubic color bad hl g).1
  have pair {u v : Keep a b} (uv : u≠v) (au : G.Adj a u.val) (av : G.Adj a v.val) :
      u.val=p ∧ v.val=q ∨ u.val=q ∧ v.val=p := by
    have une : u.val≠v.val := fun e => uv (Subtype.ext e)
    have h := all _ au u.property.2
    have h' := all _ av v.property.2
    grind
  have rf := pair (f.toHom.map_adj ij).ne ai aj
  have rg := pair (g.toHom.map_adj xy).ne ax ay
  apply dis i j x y ij xy
  rcases rf with ⟨a₁,a₂⟩|⟨a₁,a₂⟩ <;> rcases rg with ⟨b₁,b₂⟩|⟨b₁,b₂⟩ <;>
    first | exact Or.inl ⟨Subtype.ext (a₁.trans b₁.symm),Subtype.ext (a₂.trans b₂.symm)⟩ |
            exact Or.inr ⟨Subtype.ext (a₁.trans b₂.symm),Subtype.ext (a₂.trans b₁.symm)⟩

end Erdos64.CubicSmoothing
end
