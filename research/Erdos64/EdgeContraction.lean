/-
Formalization by @bmander for the Left to Solve collaboration.
-/
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Contractions in a smallest Erdős–Gyárfás counterexample

Guillaume Ducoffe and Bogdan Dumitru, *Towards a More Structured Search for
Erdős-Gyárfás Counter-Examples*, Lemma 2.1 (https://arxiv.org/abs/2609.28594),
give the single-edge contraction argument formalized in `minimal_edge`.
The four-cycle construction in `square` follows the project's R2 reduction
by @zarnab222-dev.

The closed-neighbourhood contraction gives a stronger type of witness:
`minimal_vertex_detour` finds two neighbours of each vertex joined by a
power-of-two path whose interior avoids the entire closed neighbourhood.
In particular, `minimal_vertex_even_cycle` gives a simple cycle through
each vertex with length two more than a power of two.

For the star quotient, the absence of a four-cycle makes the graph on the
neighbours of the centre a matching together with isolated vertices. Thus
every neighbour has at least one edge leaving the closed neighbourhood.
Two different neighbours cannot share an outside neighbour, again because
that would give a four-cycle. These observations preserve the degree lower
bound both at the contracted vertex and elsewhere. A dyadic cycle in the
quotient has to cross the contracted vertex using different original
neighbours: if it avoided the vertex, or used the same neighbour on both
sides, it would already lift to a dyadic cycle. The remaining case gives
the path in `minimal_vertex_detour`.

`suffices_edge_and_detour` makes the remaining implication explicit.
-/

/-! ## Simple paths and cycles with a prescribed edge -/

section
open SimpleGraph
namespace Erdos64.EdgeContraction

/-- An ordered simple path with s edges, including its endpoints. -/
structure Chain {V : Type*} (G : SimpleGraph V) (s : ℕ) where
  v : Fin (s+1) ↪ V
  adj : ∀ i : Fin s, G.Adj (v i.castSucc) (v i.succ)

variable {V : Type*} {G : SimpleGraph V} {s : ℕ}

def Chain.prepend (p : Chain G s) (x : V) (fresh : x ∉ Set.range p.v)
    (edge : G.Adj x (p.v 0)) : Chain G (s+1) where
  v := Fin.Embedding.cons p.v fresh
  adj i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.Embedding.coe_cons] using edge
    · simpa [Fin.castSucc_succ,Fin.Embedding.coe_cons] using p.adj j

def Chain.appendVertex (p : Chain G s) (x : V) (fresh : x ∉ Set.range p.v)
    (edge : G.Adj (p.v (Fin.last s)) x) : Chain G (s+1) where
  v := Fin.Embedding.snoc p.v fresh
  adj i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Fin.Embedding.coe_snoc] using edge
    · simpa [← Fin.castSucc_succ,Fin.Embedding.coe_snoc] using p.adj j

theorem successor_val (i : Fin (s+1)) :
    (i+1).val = if i.val+1 < s+1 then i.val+1 else 0 := by
  rw [Fin.val_add_one]; simp only [Fin.ext_iff,Fin.val_last]; split <;> split <;> omega

theorem Chain.contained (p : Chain G s) (hs : 2 ≤ s) (edge : G.Adj (p.v (Fin.last s)) (p.v 0)) :
    cycleGraph (s+1) ⊑ G := by
  obtain ⟨t,rfl⟩ : ∃ t, s=t+1 := ⟨s-1,by omega⟩
  have step (i : Fin (t+2)) : G.Adj (p.v i) (p.v (i+1)) := by
    by_cases last : i.val = t+1
    · have e : i=Fin.last (t+1) := Fin.ext last
      have n : i+1=0 := Fin.ext (by rw [successor_val]; simp [last])
      rw [n,e]; exact edge
    · let j : Fin (t+1) := ⟨i.val,by omega⟩
      have a : j.castSucc=i := Fin.ext rfl
      have b : j.succ=i+1 := Fin.ext (by rw [successor_val]; simp [j,show i.val+1<t+2 by omega])
      simpa only [a,b] using p.adj j
  refine ⟨⟨⟨p.v,?_⟩,p.v.injective⟩⟩
  intro i j hij
  rcases cycleGraph_adj.mp hij with h|h
  · have e : i=j+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    exact e ▸ (step j).symm
  · have e : j=i+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp h)
    exact e ▸ step i

/-- A cycle with a distinguished closing edge ab, given in either orientation. -/
def Around {V : Type*} (G : SimpleGraph V) (a b : V) (n : ℕ) : Prop :=
  ∃ (s : ℕ) (p : Chain G s), s+1=n ∧ G.Adj a b ∧
    ((p.v 0=a ∧ p.v (Fin.last s)=b) ∨ (p.v 0=b ∧ p.v (Fin.last s)=a))

theorem Chain.cross {a b : V} (p : Chain G s)
    (ha : a ∉ Set.range p.v) (hb : b ∉ Set.range p.v) (ab : G.Adj a b)
    (head : G.Adj a (p.v 0)) (tail : G.Adj (p.v (Fin.last s)) b) : Around G a b (s+3) := by
  let q := p.prepend a ha head
  have fresh : b ∉ Set.range q.v := by
    simp only [q,prepend,Fin.Embedding.coe_cons,Fin.range_cons]
    simpa [ab.ne.symm] using hb
  have edge : G.Adj (q.v (Fin.last (s+1))) b := by simpa [q,prepend] using tail
  let r := q.appendVertex b fresh edge
  refine ⟨s+2,r,rfl,ab,Or.inl ⟨?_,?_⟩⟩
  · change r.v ((0 : Fin (s+2)).castSucc) = a
    simp [r,appendVertex,q,prepend]
  · simp [r,appendVertex]

theorem Around.symm {a b : V} {n : ℕ} (w : Around G a b n) : Around G b a n := by
  obtain ⟨s,p,e,h,d⟩ := w
  exact ⟨s,p,e,h.symm,d.symm⟩

theorem Around.contained {a b : V} {n : ℕ} (w : Around G a b n) (hn : 3 ≤ n) :
    cycleGraph n ⊑ G := by
  obtain ⟨s,p,rfl,edge,h⟩ := w
  apply p.contained (by omega)
  rcases h with ⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] <;> first | exact edge | exact edge.symm

end Erdos64.EdgeContraction
end

/-! ## Contracting a single edge -/

section
open SimpleGraph Finset
namespace Erdos64.EdgeContraction

/-- Contract the edge ab by retaining a as its representative. -/
def contract {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph {v : V // v ≠ b} where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨ (x.val = a ∧ G.Adj b y) ∨ (y.val = a ∧ G.Adj b x))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Without a common neighbour, contraction preserves the degree lower bound. -/
theorem contract_minDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (ab : G.Adj a b)
    (tri : ∀ x, G.Adj a x → ¬ G.Adj b x) (h : 3 ≤ G.minDegree)
    [DecidableRel (contract G a b).Adj] : 3 ≤ (contract G a b).minDegree := by
  classical
  let Y := {v : V // v ≠ b}
  let A : Y := ⟨a,ab.ne⟩
  have : Nonempty Y := ⟨A⟩
  let C := contract G a b
  apply C.le_minDegree_of_forall_le_degree
  intro x
  have hi (z : V) : 3 ≤ (G.neighborFinset z).card := h.trans (G.minDegree_le_degree z)
  by_cases root : x.val = a
  · obtain ⟨u, hu, hua⟩ : ∃ u, G.Adj b u ∧ u ≠ a := by
      by_contra! hh
      have sub : G.neighborFinset b ⊆ {a} := fun y hy => by simp [hh y ((G.mem_neighborFinset b y).mp hy)]
      have := card_le_card sub
      simp at this
      exact (by have low := h.trans (G.minDegree_le_degree b); omega)
    let f (v : V) : Y := if hv : v = b then ⟨u,hu.ne.symm⟩ else ⟨v,hv⟩
    have incl : ∀ v ∈ G.neighborFinset a, f v ∈ C.neighborFinset x := by
      intro v hv
      have edge := (G.mem_neighborFinset a v).mp hv
      apply (C.mem_neighborFinset ..).mpr
      by_cases eq : v = b
      · subst v
        exact ⟨fun he => hua (by simpa [f,root] using (congrArg Subtype.val he).symm),
          Or.inr (Or.inl ⟨root,by simpa [f] using hu⟩)⟩
      · exact ⟨fun he => edge.ne (by simpa [f,eq,root] using congrArg Subtype.val he),
          Or.inl (by simpa [f,eq,root] using edge)⟩
    have inj : Set.InjOn f ↑(G.neighborFinset a) := by
      intro v hv w hw eq
      have hv' := (G.mem_neighborFinset a v).mp hv
      have hw' := (G.mem_neighborFinset a w).mp hw
      have val := congrArg Subtype.val eq
      by_cases vb : v = b <;> by_cases wb : w = b <;> simp only [f,vb,wb,↓reduceDIte] at val
      · exact vb.trans wb.symm
      · exact False.elim (tri u (val.symm ▸ hw') hu)
      · exact False.elim (tri u (val ▸ hv') hu)
      · exact val
    exact (hi a).trans (card_le_card_of_injOn f incl inj)
  · let f (v : V) : Y := if hv : v = b then A else ⟨v,hv⟩
    have incl : ∀ v ∈ G.neighborFinset x.val, f v ∈ C.neighborFinset x := by
      intro v hv
      have edge := (G.mem_neighborFinset x.val v).mp hv
      apply (C.mem_neighborFinset ..).mpr
      by_cases eq : v = b
      · subst v
        simpa [f,A] using (show C.Adj x A from ⟨fun hh => root (congrArg Subtype.val hh), Or.inr (Or.inr ⟨rfl,edge.symm⟩)⟩)
      · exact ⟨fun he => edge.ne (by simpa [f,eq] using congrArg Subtype.val he), Or.inl (by simpa [f,eq] using edge)⟩
    have inj : Set.InjOn f ↑(G.neighborFinset x.val) := by
      intro v hv w hw eq
      have hv' := ((G.mem_neighborFinset x.val v).mp hv).symm
      have hw' := ((G.mem_neighborFinset x.val w).mp hw).symm
      have val := congrArg Subtype.val eq
      by_cases vb : v = b <;> by_cases wb : w = b <;> simp only [f,A,vb,wb,↓reduceDIte] at val
      · exact vb.trans wb.symm
      · exact False.elim (tri x.val (val.symm ▸ hw') (vb ▸ hv'))
      · exact False.elim (tri x.val (val ▸ hv') (wb ▸ hw'))
      · exact val
    exact (hi x.val).trans (card_le_card_of_injOn f incl inj)

end Erdos64.EdgeContraction
end

/-! ## Lifting a cycle across an edge contraction -/

section
open SimpleGraph
namespace Erdos64.EdgeContraction

theorem lift_cycle {V : Type*} (G : SimpleGraph V) {a b : V} (ab : G.Adj a b)
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ contract G a b) :
    cycleGraph n ⊑ G ∨ Around G a b (n+1) := by
  classical
  obtain ⟨s,rfl⟩ : ∃ s, n=s+3 := ⟨n-3,by omega⟩
  obtain ⟨f⟩ := cycle
  let C := contract G a b
  by_cases hit : ∃ j, (f j).val=a
  swap
  · left
    refine ⟨⟨⟨fun i => (f i).val,?_⟩,Subtype.val_injective.comp f.injective⟩⟩
    intro i j e
    rcases (f.toHom.map_adj e).2 with adj|⟨h,_⟩|⟨h,_⟩
    · exact adj
    · exact (hit ⟨i,h⟩).elim
    · exact (hit ⟨j,h⟩).elim
  obtain ⟨j,hit⟩ := hit
  let g : Fin (s+3) ↪ {v : V // v≠b} := ⟨fun i => f (i+j),fun _ _ e => add_right_cancel (f.injective e)⟩
  have root : (g 0).val=a := by change (f (0+j)).val=a; simpa using hit
  have step (i : Fin (s+3)) : C.Adj (g i) (g (i+1)) := by
    apply f.toHom.map_adj
    apply cycleGraph_adj.mpr
    right
    abel
  have fresh (i : Fin (s+2)) : (g i.succ).val ≠ a := fun e =>
    i.succ_ne_zero (g.injective (Subtype.ext (e.trans root.symm)))
  let row : Fin (s+2) ↪ V := ⟨fun i => (g i.succ).val,Subtype.val_injective.comp (g.injective.comp (Fin.succ_injective _))⟩
  let p : Chain G (s+1) := ⟨row,by
    intro i
    have e : i.castSucc.succ+1=i.succ.succ := Fin.ext (by
      rw [successor_val]; simp [Fin.val_succ,show i.val+1+1<s+3 by omega])
    have h := step i.castSucc.succ
    rw [e] at h
    exact h.2.elim id (fun k => k.elim (fun v => (fresh i.castSucc v.1).elim) (fun v => (fresh i.succ v.1).elim))⟩
  have na : a ∉ Set.range p.v := fun ⟨i,e⟩ => fresh i e
  have nb : b ∉ Set.range p.v := fun ⟨i,e⟩ => (g i.succ).property e
  have head : G.Adj a (p.v 0) ∨ G.Adj b (p.v 0) := by
    have h := step 0
    rw [zero_add] at h
    rcases h.2 with e|⟨_,e⟩|⟨e,_⟩
    · exact Or.inl (root ▸ e)
    · exact Or.inr e
    · exact (fresh 0 e).elim
  have tail : G.Adj a (p.v (Fin.last (s+1))) ∨ G.Adj b (p.v (Fin.last (s+1))) := by
    have h := step (Fin.last (s+2))
    have endEq : Fin.last (s+2)+1=0 := Fin.ext (by rw [successor_val]; simp)
    rw [endEq] at h
    rcases h.2 with e|⟨e,_⟩|⟨_,e⟩
    · exact Or.inl (root ▸ e.symm)
    · exact (fresh (Fin.last (s+1)) e).elim
    · exact Or.inr e
  have same (z : V) (hz : z ∉ Set.range p.v) (first : G.Adj z (p.v 0))
      (last : G.Adj z (p.v (Fin.last (s+1)))) : cycleGraph (s+3) ⊑ G := by
    apply (p.prepend z hz first).contained (by omega)
    simpa [Chain.prepend] using last.symm
  rcases head with ha|hb <;> rcases tail with ta|tb
  · exact Or.inl (same a na ha ta)
  · exact Or.inr (p.cross na nb ab ha tb.symm)
  · exact Or.inr (p.cross nb na ab.symm hb ta.symm).symm
  · exact Or.inl (same b nb hb tb)

end Erdos64.EdgeContraction
end

/-! ## The edge condition in a smallest counterexample -/

section
open SimpleGraph
namespace Erdos64.EdgeContraction

universe u

def HasDyadic {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length=2^k

theorem triangle_around {V : Type u} {G : SimpleGraph V} {a b x : V}
    (ab : G.Adj a b) (h : G.Adj a x) (h' : G.Adj b x) : Around G a b 3 := by
  let p : Chain G 0 := ⟨⟨fun _ => x,fun i j _ => Fin.ext (by omega)⟩,fun i => i.elim0⟩
  apply p.cross _ _ ab h h'.symm
  · exact fun ⟨_,e⟩ => h.ne e.symm
  · exact fun ⟨_,e⟩ => h'.ne e.symm

/-- Ducoffe–Dumitru Lemma 2.1, with the stronger k≥2 output on a triangle-free edge. -/
theorem minimal_edge_without_triangle {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minDeg : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    {a b : V} (ab : G.Adj a b)
    (noTriangle : ∀ x, G.Adj a x → ¬ G.Adj b x) :
    ∃ k : ℕ, 2 ≤ k ∧ Around G a b (2^k+1) := by
  classical
  have hd := contract_minDegree G ab noTriangle minDeg
  have size : Fintype.card {x : V // x≠b} < Fintype.card V :=
    Fintype.card_subtype_lt (x:=b) (by simp)
  obtain ⟨k,x,p,hk,hcy,hlen⟩ := smaller _ (contract G a b) size hd
  have hn : 3 ≤ 2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  have hc := (cycleGraph_isContained_iff hn).mpr ⟨x,p,hcy,hlen⟩
  rcases lift_cycle G ab hn hc with same|cross
  · obtain ⟨z,q,hq,e⟩ := (cycleGraph_isContained_iff hn).mp same
    exact (bad ⟨k,z,q,hk,hq,e⟩).elim
  · exact ⟨k,hk,cross⟩

/-- Ducoffe–Dumitru Lemma 2.1, with the stronger k≥2 output on a triangle-free edge. -/
theorem minimal_edge {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minDeg : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    {a b : V} (ab : G.Adj a b) :
    Around G a b 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ Around G a b (2^k+1) := by
  classical
  by_cases tr : ∃ x, G.Adj a x ∧ G.Adj b x
  · obtain ⟨x,u,v⟩ := tr
    exact Or.inl (triangle_around ab u v)
  exact Or.inr (minimal_edge_without_triangle G minDeg bad smaller ab
    (fun x ha hb => tr ⟨x,ha,hb⟩))

/-- It suffices to settle graphs in which every edge closes a path of dyadic length. -/
theorem suffices_edge_covered
    (hard : ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      3 ≤ G.minDegree → (∀ a b, G.Adj a b →
        Around G a b 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ Around G a b (2^k+1)) → HasDyadic G) :
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      3 ≤ G.minDegree → HasDyadic G := by
  suffices allN : ∀ n : ℕ, ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ G.minDegree → HasDyadic G by
    intro V G _ _ h
    exact allN _ V G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G _ _ hn hd
    by_contra bad
    apply bad
    exact hard _ G hd (fun _ _ e => minimal_edge G hd bad
      (fun W H _ _ lt d => ih _ (hn ▸ lt) W H rfl d) e)

end Erdos64.EdgeContraction
end

/-! ## Edges outside triangles at odd-degree vertices -/

section
open SimpleGraph Finset
namespace Erdos64.EdgeContraction
universe u

/-- The four-cycle witness used in the project's R2 reduction by @zarnab222-dev. -/
theorem square {V : Type u} {G : SimpleGraph V} {v a w b : V}
    (va : G.Adj v a) (aw : G.Adj a w) (wb : G.Adj w b) (bv : G.Adj b v)
    (ne : a ≠ b) (other : w ≠ v) : HasDyadic G := by
  let c := Walk.cons va (Walk.cons aw (Walk.cons wb (Walk.cons bv Walk.nil)))
  refine ⟨2,v,c,by decide,?_,rfl⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  exact ⟨by simp [c,Walk.isPath_def,ne,other,va.ne.symm,aw.ne,wb.ne,bv.ne],by change 3 ≤ 4; decide⟩

/-- In a graph without a dyadic cycle, an odd-degree vertex has an incident edge
outside all triangles. The induced neighbourhood consists of isolated edges and
isolated vertices, and its cardinality is odd. -/
theorem odd_vertex_edge {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (bad : ¬HasDyadic G) {v : V} (odd : Odd (G.degree v)) :
    ∃ w, G.Adj v w ∧ ∀ x, G.Adj v x → ¬G.Adj w x := by
  classical
  let N := G.neighborSet v
  let F := G.induce N
  by_contra! fail
  have one (w : N) : F.degree w=1 := by
    obtain ⟨x,hx,hwx⟩ := fail w.val w.property
    let z : N := ⟨x,hx⟩
    have eq : F.neighborFinset w={z} := by
      ext y
      rw [mem_singleton, F.mem_neighborFinset]
      constructor
      · intro wy
        by_contra ne
        apply bad
        exact square y.property (show G.Adj w y from wy).symm hwx hx.symm
          (fun e => ne (Subtype.ext e)) w.property.ne.symm
      · rintro rfl; exact hwx
    rw [←F.card_neighborFinset_eq_degree,eq,card_singleton]
  have sum := F.sum_degrees_eq_twice_card_edges
  simp only [one,sum_const,card_univ,nsmul_eq_mul,mul_one] at sum
  have card : Fintype.card N=G.degree v := G.card_neighborSet_eq_degree v
  obtain ⟨l,hl⟩ := odd
  change Fintype.card N = 2*F.edgeFinset.card at sum
  rw [card,hl] at sum
  omega

/-- Every odd-degree vertex of a smallest counterexample is on a 5-, 9-, 17-, ...
cycle through an edge which lies in no triangle. -/
theorem minimal_odd_vertex {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    {v : V} (odd : Odd (G.degree v)) :
    ∃ w, G.Adj v w ∧ (∀ x, G.Adj v x → ¬G.Adj w x) ∧
      ∃ k : ℕ, 2 ≤ k ∧ Around G v w (2^k+1) := by
  obtain ⟨w,e,t⟩ := odd_vertex_edge G bad odd
  exact ⟨w,e,t,minimal_edge_without_triangle G h bad smaller e t⟩

end Erdos64.EdgeContraction
end

/-! ## Intersections of equal-length return paths -/

section
open SimpleGraph
namespace Erdos64.EdgeContraction
universe u

theorem Chain.to_path {V : Type u} {G : SimpleGraph V} {s : ℕ} (p : Chain G s) :
    ∃ q : G.Walk (p.v 0) (p.v (Fin.last s)), q.IsPath ∧ q.length=s := by
  let l := List.ofFn p.v
  have hn : l ≠ [] := by simp [l]
  have chain : l.IsChain G.Adj := List.isChain_ofFn.mpr (fun i hi => p.adj ⟨i,by omega⟩)
  let q := Walk.ofSupport l hn chain
  have start : l.head hn = p.v 0 := by simp [l]
  have stop : l.getLast hn = p.v (Fin.last s) := List.getLast_ofFn_succ _
  refine ⟨q.copy start stop,?_,?_⟩
  · rw [Walk.isPath_copy,Walk.isPath_def]
    simpa [q,l] using List.nodup_ofFn_ofInjective p.v.injective
  · simp [q,l]

theorem Around.return_path {V : Type u} {G : SimpleGraph V} {a b : V} {n : ℕ}
    (cycle : Around G a b (n+1)) : ∃ p : G.Walk a b, p.IsPath ∧ p.length=n := by
  obtain ⟨s,chain,eq,_,orient⟩ := cycle
  obtain ⟨q,hq,le⟩ := chain.to_path
  have size : q.length=n := by omega
  rcases orient with ⟨a',b'⟩|⟨b',a'⟩
  · exact ⟨q.copy a' b',(Walk.isPath_copy ..).mpr hq,by simpa using size⟩
  · exact ⟨q.reverse.copy a' b',(Walk.isPath_copy ..).mpr hq.reverse,by simpa using size⟩

/-- Opposite paths with a dyadic total length must meet away from the ends in
a counterexample; otherwise concatenation is a simple cycle of that length. -/
theorem paths_intersect {V : Type u} {G : SimpleGraph V} (bad : ¬HasDyadic G)
    {a b : V} {p : G.Walk a b} {q : G.Walk b a} (hp : p.IsPath) (hq : q.IsPath)
    {k : ℕ} (hk : 2 ≤ k) (size : p.length+q.length = 2^k) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ∈ p.support.tail ∧ x ∈ q.support.tail := by
  have pow : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have dis : ¬p.support.tail.Disjoint q.support.tail := fun d => bad
    ⟨k,a,p.append q,hk,hp.isCycle_append hq d (by omega),by simpa using size⟩
  rw [List.disjoint_left] at dis
  push Not at dis
  obtain ⟨x,xp,xq⟩ := dis
  have notstart {u v : V} {r : G.Walk u v} (path : r.IsPath) : u ∉ r.support.tail := by
    have nd := path.support_nodup
    rw [← r.cons_tail_support] at nd
    exact (List.nodup_cons.mp nd).1
  exact ⟨x,fun e => notstart hp (e ▸ xp), fun e => notstart hq (e ▸ xq),xp,xq⟩

/-- A certificate necessary at every odd-degree vertex of a smallest
counterexample: a dyadic-length path whose interior meets every opposite simple
path of the same length. Its endpoints are adjacent and have no common neighbour. -/
theorem minimal_odd_return_paths {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    {a : V} (odd : Odd (G.degree a)) :
    ∃ b, G.Adj a b ∧ (∀ x, G.Adj a x → ¬ G.Adj b x) ∧
      ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ p.length=2^k ∧
      ∀ q : G.Walk b a, q.IsPath → q.length=2^k →
        ∃ x, x≠a ∧ x≠b ∧ x∈p.support.tail ∧ x∈q.support.tail := by
  obtain ⟨b,edge,noTriangle,k,hk,cycle⟩ := minimal_odd_vertex G h bad smaller odd
  obtain ⟨p,hp,plen⟩ := cycle.return_path
  refine ⟨b,edge,noTriangle,k,p,hk,hp,plen,?_⟩
  intro q hq qlen
  apply paths_intersect bad hp hq (k:=k+1) (by omega)
  rw [plen,qlen,pow_succ]; omega

end Erdos64.EdgeContraction
end

/-! ## Contracting a closed neighbourhood -/

section
open SimpleGraph Finset
namespace Erdos64.EdgeContraction
universe u

/-- In a graph without a four-cycle, distinct vertices have at most one common neighbour. -/
theorem common_unique {V : Type u} {G : SimpleGraph V} (bad : ¬ HasDyadic G)
    {a x y z : V} (different : x ≠ a) (ay : G.Adj a y) (xy : G.Adj x y)
    (az : G.Adj a z) (xz : G.Adj x z) : y=z := by
  by_contra ne
  exact bad (square ay xy.symm xz az.symm ne different)

/-- Contract the entire closed neighbourhood of a to a single vertex represented by a. -/
def star {V : Type u} (G : SimpleGraph V) (a : V) : SimpleGraph {x : V // ¬ G.Adj a x} where
  Adj x y := x ≠ y ∧ (G.Adj x y ∨
    (x.val=a ∧ ∃ z, G.Adj a z ∧ G.Adj z y) ∨
    (y.val=a ∧ ∃ z, G.Adj a z ∧ G.Adj z x))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem star_minDegree {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (minimum : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    [DecidableRel (star G a).Adj] : 3 ≤ (star G a).minDegree := by
  classical
  let Y := {x : V // ¬G.Adj a x}
  let A : Y := ⟨a,G.irrefl⟩
  let C := star G a
  have : Nonempty Y := ⟨A⟩
  have low (x : V) : 3 ≤ (G.neighborFinset x).card := minimum.trans (G.minDegree_le_degree x)
  have extLeaf (l : V) (al : G.Adj a l) : ∃ z, G.Adj l z ∧ z≠a ∧ ¬G.Adj a z := by
    by_contra! fail
    obtain ⟨w,lw,wa⟩ : ∃ w, G.Adj l w ∧ w≠a := by
      by_contra! all
      have small : G.neighborFinset l ⊆ {a} := fun y hy => by simp [all y ((G.mem_neighborFinset ..).mp hy)]
      have hi := card_le_card small
      simp only [card_singleton] at hi
      have := low l
      omega
    have aw := fail w lw wa
    have small : G.neighborFinset l ⊆ {a,w} := by
      intro y hy
      have ly := (G.mem_neighborFinset ..).mp hy
      by_cases ya : y=a
      · simp [ya]
      have yw := common_unique bad al.ne.symm (fail y ly ya) ly aw lw
      simp [yw]
    have hi := card_le_card small
    have atMost := Finset.card_insert_le a ({w} : Finset V)
    simp only [card_singleton] at atMost
    have := low l
    omega
  apply C.le_minDegree_of_forall_le_degree
  intro x
  by_cases root : x.val=a
  · choose ext hExt using extLeaf
    let f (l : V) : Y := if al : G.Adj a l then ⟨ext l al,(hExt l al).2.2⟩ else A
    have incl : ∀ l ∈ G.neighborFinset a, f l ∈ C.neighborFinset x := by
      intro l hl
      have al := (G.mem_neighborFinset ..).mp hl
      apply (C.mem_neighborFinset ..).mpr
      refine ⟨fun e => (hExt l al).2.1 (by simpa [f,al,root] using (congrArg Subtype.val e).symm),?_⟩
      exact Or.inr (Or.inl ⟨root,l,al,by simpa [f,al] using (hExt l al).1⟩)
    have inj : Set.InjOn f ↑(G.neighborFinset a) := by
      intro l hl r hr eq
      have al := (G.mem_neighborFinset ..).mp hl
      have ar := (G.mem_neighborFinset ..).mp hr
      have same : ext l al=ext r ar := by simpa [f,al,ar] using congrArg Subtype.val eq
      exact common_unique bad (hExt l al).2.1 al (hExt l al).1.symm ar (same ▸ (hExt r ar).1.symm)
    exact (low a).trans (card_le_card_of_injOn f incl inj)
  · let f (l : V) : Y := if al : G.Adj a l then A else ⟨l,al⟩
    have incl : ∀ l ∈ G.neighborFinset x.val, f l ∈ C.neighborFinset x := by
      intro l hl
      have xl := (G.mem_neighborFinset ..).mp hl
      apply (C.mem_neighborFinset ..).mpr
      by_cases al : G.Adj a l
      · exact ⟨fun e => root (by simpa [f,al,A] using congrArg Subtype.val e),
          Or.inr (Or.inr ⟨by simp [f,al,A],l,al,xl.symm⟩)⟩
      · exact ⟨fun e => xl.ne (by simpa [f,al] using congrArg Subtype.val e),
          Or.inl (by simpa [f,al] using xl)⟩
    have inj : Set.InjOn f ↑(G.neighborFinset x.val) := by
      intro l hl r hr eq
      have xl := (G.mem_neighborFinset ..).mp hl
      have xr := (G.mem_neighborFinset ..).mp hr
      have val := congrArg Subtype.val eq
      by_cases al : G.Adj a l <;> by_cases ar : G.Adj a r <;> simp only [f,al,ar,↓reduceDIte,A] at val
      · exact common_unique bad root al xl ar xr
      · exact False.elim (x.property (val.symm ▸ xr.symm))
      · exact False.elim (x.property (val ▸ xl.symm))
      · exact val
    exact (low x.val).trans (card_le_card_of_injOn f incl inj)

end Erdos64.EdgeContraction
end

/-! ## Power-of-two paths outside a closed neighbourhood -/

section
open SimpleGraph
namespace Erdos64.EdgeContraction
universe u

/-- Two distinct neighbours of a are joined by a path of length n whose
internal vertices are outside the closed neighbourhood of a. The tuple p
enumerates exactly the internal vertices. -/
def Detour {V : Type u} (G : SimpleGraph V) (a : V) (n : ℕ) : Prop :=
  ∃ (b c : V) (s : ℕ) (p : Chain G s), b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧
    s+2=n ∧ G.Adj b (p.v 0) ∧ G.Adj c (p.v (Fin.last s)) ∧
    ∀ i, p.v i ≠ a ∧ ¬G.Adj a (p.v i)

theorem Detour.around {V : Type u} {G : SimpleGraph V} {a : V} {n : ℕ}
    (route : Detour G a n) : ∃ z, Around G a z (n+2) := by
  obtain ⟨b,c,s,p,diff,ab,ac,rfl,first,last,exterior⟩ := route
  have leafFresh {z : V} (edge : G.Adj a z) : z ∉ Set.range p.v :=
    fun ⟨i,e⟩ => (exterior i).2 (e ▸ edge)
  let q := p.prepend b (leafFresh ab) first
  have toLast : q.v (Fin.last (s+1))=p.v (Fin.last s) := by simp [q,Chain.prepend]
  have na : a ∉ Set.range p.v := fun ⟨i,e⟩ => (exterior i).1 e
  have qa : a ∉ Set.range q.v := by
    simp only [q,Chain.prepend,Fin.Embedding.coe_cons,Fin.range_cons]
    simpa [ab.ne] using na
  have qc : c ∉ Set.range q.v := by
    simp only [q,Chain.prepend,Fin.Embedding.coe_cons,Fin.range_cons]
    simpa [Ne.symm diff] using leafFresh ac
  exact ⟨c,q.cross qa qc ac (by simpa [q,Chain.prepend] using ab)
    (by rw [toLast]; exact last.symm)⟩

/-- A cycle in the star quotient either keeps its length or acquires two edges
and goes through the prescribed centre a. -/
theorem lift_star_detour {V : Type u} (G : SimpleGraph V) (a : V)
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ star G a) :
    cycleGraph n ⊑ G ∨ Detour G a n := by
  classical
  obtain ⟨s,rfl⟩ : ∃ s, n=s+3 := ⟨n-3,by omega⟩
  obtain ⟨f⟩ := cycle
  let C := star G a
  by_cases hit : ∃ j, (f j).val=a
  swap
  · left
    refine ⟨⟨⟨fun i => (f i).val,?_⟩,Subtype.val_injective.comp f.injective⟩⟩
    intro i j e
    rcases (f.toHom.map_adj e).2 with adj|⟨h,_⟩|⟨h,_⟩
    · exact adj
    · exact (hit ⟨i,h⟩).elim
    · exact (hit ⟨j,h⟩).elim
  obtain ⟨j,hit⟩ := hit
  let g : Fin (s+3) ↪ {v : V // ¬G.Adj a v} :=
    ⟨fun i => f (i+j),fun _ _ e => add_right_cancel (f.injective e)⟩
  have root : (g 0).val=a := by change (f (0+j)).val=a; simpa using hit
  have step (i : Fin (s+3)) : C.Adj (g i) (g (i+1)) := by
    apply f.toHom.map_adj
    apply cycleGraph_adj.mpr
    right
    abel
  have fresh (i : Fin (s+2)) : (g i.succ).val ≠ a := fun e =>
    i.succ_ne_zero (g.injective (Subtype.ext (e.trans root.symm)))
  let row : Fin (s+2) ↪ V :=
    ⟨fun i => (g i.succ).val,Subtype.val_injective.comp (g.injective.comp (Fin.succ_injective _))⟩
  let p : Chain G (s+1) := ⟨row,by
    intro i
    have e : i.castSucc.succ+1=i.succ.succ := Fin.ext (by
      rw [successor_val]; simp [Fin.val_succ,show i.val+1+1<s+3 by omega])
    have h := step i.castSucc.succ
    rw [e] at h
    exact h.2.elim id (fun k => k.elim (fun v => (fresh i.castSucc v.1).elim)
      (fun v => (fresh i.succ v.1).elim))⟩
  have leafFresh {z : V} (edge : G.Adj a z) : z ∉ Set.range p.v :=
    fun ⟨i,e⟩ => (g i.succ).property (show G.Adj a (p.v i) by rw [e]; exact edge)
  have ports {u v : {x : V // ¬G.Adj a x}} (e : C.Adj u v) (ur : u.val=a) (vr : v.val≠a) :
      ∃ z, G.Adj a z ∧ G.Adj z v := by
    rcases e.2 with adj|⟨_,h⟩|⟨eq,_⟩
    · exact False.elim (v.property ((congrArg (fun t : V => G.Adj t v.val) ur).mp adj))
    · exact h
    · exact False.elim (vr eq)
  have head := step 0
  rw [zero_add] at head
  obtain ⟨b,ab,first⟩ := ports head root (fresh 0)
  have tail := step (Fin.last (s+2))
  have endEq : Fin.last (s+2)+1=0 := Fin.ext (by rw [successor_val]; simp)
  rw [endEq] at tail
  obtain ⟨c,ac,last⟩ := ports tail.symm root (fresh (Fin.last (s+1)))
  have lastEdge : G.Adj c (p.v (Fin.last (s+1))) := last
  let q := p.prepend b (leafFresh ab) first
  have toLast : q.v (Fin.last (s+2))=p.v (Fin.last (s+1)) := by simp [q,Chain.prepend]
  by_cases eq : b=c
  · left
    apply q.contained (by omega)
    rw [toLast]
    simpa [q,Chain.prepend,eq] using lastEdge.symm
  · exact Or.inr ⟨b,c,s+1,p,eq,ab,ac,rfl,first,lastEdge,fun i => ⟨fresh i,(g i.succ).property⟩⟩

theorem lift_star_cycle {V : Type u} (G : SimpleGraph V) (a : V)
    {n : ℕ} (hn : 3 ≤ n) (cycle : cycleGraph n ⊑ star G a) :
    cycleGraph n ⊑ G ∨ ∃ z, Around G a z (n+2) :=
  (lift_star_detour G a hn cycle).imp_right Detour.around

/-- Every vertex of a vertex-minimal counterexample belongs to a simple cycle
of length 2^k + 2, k ≥ 2. -/
theorem minimal_vertex_detour {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minDeg : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    (a : V) : ∃ k : ℕ, 2 ≤ k ∧ Detour G a (2^k) := by
  classical
  obtain ⟨b,ab⟩ := (G.degree_pos_iff_exists_adj a).mp
    (show 0 < G.degree a by have := minDeg.trans (G.minDegree_le_degree a); omega)
  have size : Fintype.card {x : V // ¬G.Adj a x} < Fintype.card V :=
    Fintype.card_subtype_lt (x:=b) (by simpa)
  obtain ⟨k,x,p,hk,hcy,hlen⟩ := smaller _ (star G a) size (star_minDegree G a minDeg bad)
  have hn : 3 ≤ 2^k := by have := Nat.pow_le_pow_right (by decide : 0<2) hk; omega
  have hc := (cycleGraph_isContained_iff hn).mpr ⟨x,p,hcy,hlen⟩
  rcases lift_star_detour G a hn hc with same|route
  · obtain ⟨y,q,hq,e⟩ := (cycleGraph_isContained_iff hn).mp same
    exact (bad ⟨k,y,q,hk,hq,e⟩).elim
  · exact ⟨k,hk,route⟩

theorem minimal_vertex_even_cycle {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minDeg : 3 ≤ G.minDegree) (bad : ¬ HasDyadic G)
    (smaller : ∀ (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree → HasDyadic H)
    (a : V) : ∃ (k : ℕ) (z : V), 2 ≤ k ∧ Around G a z (2^k+2) := by
  obtain ⟨k,hk,route⟩ := minimal_vertex_detour G minDeg bad smaller a
  obtain ⟨z,cycle⟩ := route.around
  exact ⟨k,z,hk,cycle⟩

/-- It suffices to force a dyadic cycle in graphs satisfying both the edge
condition and the stronger neighbourhood detour condition at every vertex. -/
theorem suffices_edge_and_detour
    (hard : ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      3 ≤ G.minDegree → (∀ a b, G.Adj a b →
        Around G a b 3 ∨ ∃ k : ℕ, 2 ≤ k ∧ Around G a b (2^k+1)) →
      (∀ a, ∃ k : ℕ, 2 ≤ k ∧ Detour G a (2^k)) → HasDyadic G) :
    ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      3 ≤ G.minDegree → HasDyadic G := by
  suffices allN : ∀ n : ℕ, ∀ (V : Type u) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → 3 ≤ G.minDegree → HasDyadic G by
    intro V G _ _ h
    exact allN _ V G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G _ _ hn hd
    by_contra bad
    have smaller (W : Type u) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj]
        (lt : Fintype.card W < Fintype.card V) (d : 3 ≤ H.minDegree) : HasDyadic H :=
      ih _ (hn ▸ lt) W H rfl d
    exact bad (hard V G hd (fun _ _ e => minimal_edge G hd bad smaller e)
      (minimal_vertex_detour G hd bad smaller))

end Erdos64.EdgeContraction
end
