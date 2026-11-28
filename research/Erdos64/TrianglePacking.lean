import research.Erdos64.EdgeContraction
import Mathlib.Data.Fin.VecNotation

/-!
# Contracting disjoint triangles in the Erdős–Gyárfás problem

Formalization by @bmander. A partition consists of triangles and uncovered
singletons. When every edge between parts has a degree-three end in a triangle,
a quotient cycle of even length n lifts to a simple cycle of exactly 2n.
Pair the consecutive parts along the cycle. In each pair, at least one part
has different entry and exit vertices. Each pair can therefore supply exactly
four vertices, using a third triangle vertex whenever necessary.

In a cubic graph without a four-cycle, the triangles are vertex-disjoint.
Contracting them preserves cubicity. Consequently a smallest cubic
counterexample must have an edge whose ends both lie outside all triangles.
-/

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

/-- Each cell is a clique. Two distinct vertices in a cell have a third
vertex in that cell. In a graph without a square these conditions say
exactly that the nonempty cells are singletons or triangles. -/
structure Cells (G : SimpleGraph V) (W : Type u) where
  cell : V → W
  onto : Function.Surjective cell
  inside : ∀ {a b}, cell a=cell b → a≠b → G.Adj a b
  third : ∀ {a b}, cell a=cell b → a≠b →
    ∃ c, cell c=cell a ∧ c≠a ∧ c≠b ∧ G.Adj a c ∧ G.Adj c b

def Cells.proper (T : Cells G W) (v : V) := ∃ u, T.cell u=T.cell v ∧ u≠v

def Cells.quotient (T : Cells G W) : SimpleGraph W where
  Adj x y := x≠y ∧ ∃ a b, T.cell a=x ∧ T.cell b=y ∧ G.Adj a b
  symm := ⟨fun _ _ ⟨ne,a,b,ax,by',ab⟩ => ⟨ne.symm,b,a,by',ax,ab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Cells.separate (T : Cells G W) (bad : ¬ HasDyadic G)
    {a b x y : V} (ab : a≠b) (same : T.cell a=T.cell b) (outside : T.cell a≠T.cell x)
    (ax : G.Adj a x) (by' : G.Adj b y) : T.cell x≠T.cell y := by
  intro xy
  by_cases e : x=y
  · subst y
    obtain ⟨c,cc,_,_,ac,cb⟩ := T.third same ab
    exact bad (square ax by'.symm cb.symm ac.symm (fun eq => outside (cc ▸ congrArg T.cell eq.symm)) ab.symm)
  · exact bad (square ax (T.inside xy e) by'.symm (T.inside same ab).symm
      (fun eq => outside (same.trans (congrArg T.cell eq).symm)) (fun eq => outside ((congrArg T.cell eq).symm.trans xy.symm)))

def fourDistinct {a b c d : V} (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d)
    (cd : c≠d) : Fin 4 ↪ V where
  toFun := ![a,b,c,d]
  inj' := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all

private theorem four_chain {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a≠c) (ad : a≠d) (bd : b≠d) :
    ∃ p : Chain G 3, p.v 0=a ∧ p.v 3=d ∧ ∀ i, p.v i=a ∨ p.v i=b ∨ p.v i=c ∨ p.v i=d := by
  let f := fourDistinct ab.ne ac ad bc.ne bd cd.ne
  refine ⟨⟨f,?_⟩,rfl,rfl,?_⟩
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact cd
  · intro i
    fin_cases i <;> solve | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

/-- A pair of consecutive triangles supplies exactly four vertices provided
one of the two is entered and exited through different vertices. -/
theorem Cells.pair_route (T : Cells G W) {a b c d : V}
    (left : T.cell a=T.cell b) (right : T.cell c=T.cell d)
    (sep : T.cell a≠T.cell c) (bc : G.Adj b c) (split : a≠b ∨ c≠d) :
    ∃ p : Chain G 3, p.v 0=a ∧ p.v 3=d ∧ ∀ i, T.cell (p.v i)=T.cell a ∨ T.cell (p.v i)=T.cell c := by
  have cross {u v : V} (hu : T.cell u=T.cell a) (hv : T.cell v=T.cell c) :
      u≠v := fun e => sep ((hu.symm.trans (congrArg T.cell e)).trans hv)
  by_cases l : a=b
  · subst b
    have cd : c≠d := split.resolve_left (by simp)
    obtain ⟨z,zc,_,_,cz,zd⟩ := T.third right cd
    obtain ⟨p,pa,pd,values⟩ := four_chain bc cz zd (cross rfl zc) (cross rfl right.symm) cd
    exact ⟨p,pa,pd,fun i => by rcases values i with e|e|e|e <;> simp_all⟩
  by_cases r : c=d
  · subst d
    obtain ⟨z,zc,_,_,az,zb⟩ := T.third left l
    obtain ⟨p,pa,pd,values⟩ := four_chain az zb bc l (cross rfl rfl) (cross zc rfl)
    exact ⟨p,pa,pd,fun i => by rcases values i with e|e|e|e <;> simp_all⟩
  obtain ⟨p,pa,pd,values⟩ := four_chain (T.inside left l) bc (T.inside right r)
    (cross rfl rfl) (cross rfl right.symm) (cross left.symm right.symm)
  exact ⟨p,pa,pd,fun i => by rcases values i with e|e|e|e <;> simp_all⟩


theorem Cells.large_port [Fintype V] [DecidableRel G.Adj] (T : Cells G W) {v x y : V}
    (proper : T.proper v) (vx : G.Adj v x) (vy : G.Adj v y) (nx : T.cell v≠T.cell x)
    (ny : T.cell v≠T.cell y) (xy : x≠y) : 4 ≤ G.degree v := by
  classical
  obtain ⟨a,ca,av⟩ := proper
  obtain ⟨b,cb,bv,ba,vb,_⟩ := T.third ca.symm av.symm
  let f := fourDistinct (a:=a) (b:=b) (c:=x) (d:=y) ba.symm
    (fun e => nx (ca.symm.trans (congrArg T.cell e))) (fun e => ny (ca.symm.trans (congrArg T.cell e)))
    (fun e => nx (cb.symm.trans (congrArg T.cell e))) (fun e => ny (cb.symm.trans (congrArg T.cell e))) xy
  have sub : ∀ t ∈ univ, f t ∈ G.neighborFinset v := by
    intro t _
    apply (G.mem_neighborFinset ..).mpr
    fin_cases t
    · exact T.inside ca.symm av.symm
    · exact vb
    · exact vx
    · exact vy
  simpa using card_le_card_of_injOn f sub f.injective.injOn

theorem advance {n : ℕ} [NeZero n] (i : Fin n) :
    (i+1).val = if i.val+1<n then i.val+1 else 0 := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ s => exact successor_val i

theorem cycle_adj_any {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : Fin n} :
    (cycleGraph n).Adj i j ↔ i-j=1 ∨ j-i=1 := by
  obtain ⟨r,rfl⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
  exact cycleGraph_adj

/-- Every even quotient cycle doubles when each cross-edge has a degree-three end. -/
theorem Cells.double_cycle [Fintype V] [DecidableRel G.Adj] (T : Cells G W)
    (critical : ∀ {x y}, G.Adj x y → T.cell x≠T.cell y → (T.proper x ∧ G.degree x=3) ∨ (T.proper y ∧ G.degree y=3))
    {m : ℕ} (hm : 2 ≤ m) (cycle : cycleGraph (2*m) ⊑ T.quotient) :
    cycleGraph (4*m) ⊑ G := by
  classical
  let : NeZero m := ⟨by omega⟩
  let : NeZero (2*m) := ⟨by omega⟩
  let : NeZero (4*m) := ⟨by omega⟩
  obtain ⟨f⟩ := cycle
  have steps (i : Fin (2*m)) : T.quotient.Adj (f i) (f (i+1)) := by
    apply f.toHom.map_adj
    apply (cycle_adj_any (by omega)).mpr
    right
    abel
  choose out dest hout hdest crossing using fun i => (steps i).2
  let enter (i : Fin (2*m)) := dest (i-1)
  have entering (i : Fin (2*m)) : T.cell (enter i)=f i := by simp [enter,hdest]
  have bridge (i : Fin (2*m)) : G.Adj (out i) (enter (i+1)) := by simpa [enter] using crossing i
  have beforeAfter (i : Fin (2*m)) : i-1≠i+1 := by
    intro e
    have h : i=(i+1)+1 := by simpa using congrArg (fun j : Fin (2*m) => j+1) e
    have v := congrArg Fin.val h
    simp only [advance] at v
    split_ifs at v <;> omega
  have high (i : Fin (2*m)) (one : enter i=out i) (proper : T.proper (out i)) : 4 ≤ G.degree (out i) := by
    apply T.large_port (x:=out (i-1)) (y:=enter (i+1)) proper
    · have prev := (bridge (i-1)).symm
      simpa [one] using prev
    · exact bridge i
    · rw [hout,hout]
      exact (by simpa using (steps (i-1)).1.symm)
    · rw [hout,entering]; exact (steps i).1
    · intro e
      have h : f (i-1) = f (i+1) := by simpa only [hout,entering] using congrArg T.cell e
      exact beforeAfter i (f.injective h)
  have splitPort (i : Fin (2*m)) : enter i≠out i ∨ enter (i+1)≠out (i+1) := by
    by_contra! e
    have ca := critical (bridge i) (show T.cell (out i)≠T.cell (enter (i+1)) by
      rw [hout,entering]; exact (steps i).1)
    rw [e.2] at ca
    rcases ca with ⟨proper,d⟩|⟨proper,d⟩
    · have := high i e.1 proper; omega
    · have := high (i+1) e.2 proper; omega
  let first (h : Fin m) : Fin (2*m) := ⟨2*h.val,by omega⟩
  have oddVal (h : Fin m) : (first h+1).val=2*h.val+1 := by
    rw [advance]; simp [first,show 2*h.val+1<2*m by omega]
  have next (h : Fin m) : first (h+1)=(first h+1)+1 := by
    apply Fin.ext
    simp only [advance,first]
    split_ifs <;> omega
  have routes (h : Fin m) :=
    T.pair_route (a:=enter (first h)) (b:=out (first h))
      (c:=enter (first h+1)) (d:=out (first h+1))
      (by rw [entering,hout]) (by rw [entering,hout])
      (by rw [entering,entering]; exact (steps _).1) (bridge _) (splitPort _)
  choose p start stop support using routes
  let group (j : Fin (4*m)) : Fin m := ⟨j.val/4,by omega⟩
  let slot (j : Fin (4*m)) : Fin 4 := ⟨j.val%4,by omega⟩
  let vertex (j : Fin (4*m)) := (p (group j)).v (slot j)
  have groupId (h : Fin m) (t : Fin 4) :
      ∃ i : Fin (2*m), T.cell ((p h).v t)=f i ∧ i.val/2=h.val := by
    rcases support h t with e|e
    · exact ⟨first h,e.trans (entering _),by dsimp [first]; omega⟩
    · exact ⟨first h+1,e.trans (entering _),by rw [oddVal]; omega⟩
  have inj : Function.Injective vertex := by
    intro i j eq
    obtain ⟨a,ha,ga⟩ := groupId (group i) (slot i)
    obtain ⟨b,hb,gb⟩ := groupId (group j) (slot j)
    have ab := f.injective (ha.symm.trans ((congrArg T.cell eq).trans hb))
    have groups : group i=group j := Fin.ext (ga.symm.trans (ab ▸ gb))
    change (p (group i)).v (slot i)=(p (group j)).v (slot j) at eq
    rw [groups] at eq
    have slots := congrArg Fin.val ((p _).v.injective eq)
    have gr := congrArg Fin.val groups
    apply Fin.ext
    dsimp [group,slot] at gr slots
    omega
  have adj (j : Fin (4*m)) : G.Adj (vertex j) (vertex (j+1)) := by
    by_cases last : j.val%4=3
    · have g : group (j+1)=group j+1 := by
        apply Fin.ext; simp only [group,advance]; split_ifs <;> omega
      have l : slot j=3 := Fin.ext last
      have z : slot (j+1)=0 := by apply Fin.ext; simp only [slot,advance]; split_ifs <;> omega
      simp only [vertex,g,l,z,start,stop,next]
      exact bridge _
    · have g : group (j+1)=group j := by
        apply Fin.ext; simp only [group,advance]; split_ifs <;> omega
      let i : Fin 3 := ⟨j.val%4,by omega⟩
      have l : slot j=i.castSucc := rfl
      have z : slot (j+1)=i.succ := by
        apply Fin.ext; simp only [slot,i,advance,Fin.val_succ]; split_ifs <;> omega
      simpa only [vertex,g,l,z] using (p (group j)).adj i
  refine ⟨⟨⟨vertex,?_⟩,inj⟩⟩
  intro i j edge
  rcases (cycle_adj_any (by omega)).mp edge with e|e
  · have eq : i=j+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
    exact eq ▸ (adj j).symm
  · have eq : j=i+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
    exact eq ▸ adj i

end Erdos64.TriangleQuotient
end

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

theorem Cells.exterior [Fintype V] [DecidableRel G.Adj] (T : Cells G W) (low : 3≤G.minDegree)
    (bad : ¬HasDyadic G) (a : V) (pa : T.proper a) : ∃ x, G.Adj a x ∧ T.cell a≠T.cell x := by
  classical
  obtain ⟨b,ba,diff⟩ := pa
  obtain ⟨c,ca,_,cb,ac,_⟩ := T.third ba.symm diff.symm
  by_contra! all
  have small : G.neighborFinset a ⊆ {b,c} := by
    intro x hx
    have ax := (G.mem_neighborFinset ..).mp hx
    by_cases xb : x=b
    · simp [xb]
    by_cases xc : x=c
    · simp [xc]
    exact False.elim (bad (square (T.inside ba.symm diff.symm) (T.inside (ba.trans (all x ax)) (Ne.symm xb))
      (T.inside ((all x ax).symm.trans ca.symm) xc) ac.symm cb.symm ax.ne.symm))
  have bound := card_le_card small
  have atMost := card_insert_le b ({c} : Finset V)
  simp only [card_singleton] at atMost
  have lower : 3 ≤ (G.neighborFinset a).card := low.trans (G.minDegree_le_degree a)
  omega

theorem Cells.minimum [Fintype V] [Fintype W] [Nonempty W] [DecidableRel G.Adj]
    (T : Cells G W) [DecidableRel T.quotient.Adj] (hd : 3≤G.minDegree) (bad : ¬HasDyadic G) :
    3 ≤ T.quotient.minDegree := by
  classical
  apply T.quotient.le_minDegree_of_forall_le_degree
  intro w
  obtain ⟨a,rfl⟩ := T.onto w
  by_cases proper : T.proper a
  · obtain ⟨b,ba,bne⟩ := proper
    obtain ⟨c,ca,cne,cb,_,_⟩ := T.third ba.symm bne.symm
    let t : Fin 3 → V := ![a,b,c]
    have same (i : Fin 3) : T.cell (t i)=T.cell a := by fin_cases i <;> first | rfl | exact ba | exact ca
    have inj : Function.Injective t := by
      intro i j eq
      fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (bne eq) | exact False.elim (bne eq.symm) | exact False.elim (cne eq) | exact False.elim (cne eq.symm) | exact False.elim (cb eq) | exact False.elim (cb eq.symm)
    have nontriv (i : Fin 3) : T.proper (t i) := by
      fin_cases i
      · exact ⟨b,ba,bne⟩
      · exact ⟨a,ba.symm,bne.symm⟩
      · exact ⟨a,ca.symm,cne.symm⟩
    choose outside edges using fun i => T.exterior hd bad (t i) (nontriv i)
    let f (i : Fin 3) := T.cell (outside i)
    have sub : ∀ i ∈ univ, f i ∈ T.quotient.neighborFinset (T.cell a) := by
      intro i _
      apply (T.quotient.mem_neighborFinset ..).mpr
      exact ⟨same i ▸ (edges i).2,t i,outside i,same i,rfl,(edges i).1⟩
    have unique : Function.Injective f := by
      intro i j eq
      by_contra ne
      exact T.separate bad (fun h => ne (inj h)) ((same i).trans (same j).symm)
        (edges i).2 (edges i).1 (edges j).1 eq
    simpa using card_le_card_of_injOn f sub unique.injOn
  · have ext {v : V} (av : G.Adj a v) : T.cell a≠T.cell v := fun e => proper ⟨v,e.symm,av.ne.symm⟩
    have sub : ∀ v ∈ G.neighborFinset a, T.cell v ∈ T.quotient.neighborFinset (T.cell a) := by
      intro v hv
      have av := (G.mem_neighborFinset ..).mp hv
      exact (T.quotient.mem_neighborFinset ..).mpr ⟨ext av,a,v,rfl,rfl,av⟩
    have inj : Set.InjOn T.cell ↑(G.neighborFinset a) := by
      intro x hx y hy eq
      by_contra ne
      have ax := (G.mem_neighborFinset ..).mp hx
      have ay := (G.mem_neighborFinset ..).mp hy
      exact T.separate bad ne eq (ext ax).symm ax.symm ay.symm rfl
    exact (hd.trans (G.minDegree_le_degree a)).trans (card_le_card_of_injOn _ sub inj)

/-- A packing of disjoint triangles with independent uncovered vertices reduces
the problem whenever each cross-edge touches a degree-three triangle vertex. -/
theorem Cells.descend [Fintype V] [Fintype W] [Nonempty W] [DecidableRel G.Adj]
    (T : Cells G W) (hd : 3≤G.minDegree) (bad : ¬HasDyadic G)
    (critical : ∀ {x y}, G.Adj x y → T.cell x≠T.cell y →
      (T.proper x ∧ G.degree x=3) ∨ (T.proper y ∧ G.degree y=3)) :
    ∃ dq : DecidableRel T.quotient.Adj, 3 ≤ @SimpleGraph.minDegree W T.quotient _ dq ∧ ¬HasDyadic T.quotient := by
  classical
  refine ⟨inferInstance,T.minimum hd bad,?_⟩
  rintro ⟨k,w,p,hk,cycle,len⟩
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  have hm : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤r)
  have downstairs : cycleGraph (2*2^r) ⊑ T.quotient :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨w,p,cycle,by simpa [pow_succ,Nat.mul_comm] using len⟩
  obtain ⟨v,c,hc,hl⟩ := (cycleGraph_isContained_iff (by omega : 3≤4*2^r)).mp
    (T.double_cycle critical hm downstairs)
  exact bad ⟨r+2,v,c,by omega,hc,by rw [hl,pow_succ,pow_succ]; omega⟩

end Erdos64.TriangleQuotient
end

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

/-- Contracting the triangles in a square-free cubic graph leaves a cubic
simple graph, including when some vertices lie in singleton cells. -/
theorem Cells.quotient_cubic [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Cells G W) [DecidableRel T.quotient.Adj] (hd : 3≤G.minDegree)
    (cubic : ∀ a, G.degree a=3) (bad : ¬HasDyadic G) (w : W) : T.quotient.degree w=3 := by
  classical
  have : Nonempty W := ⟨w⟩
  have low := (T.minimum hd bad).trans (T.quotient.minDegree_le_degree w)
  obtain ⟨v,rfl⟩ := T.onto w
  let S := ↥(T.quotient.neighborFinset (T.cell v))
  have witness (z : S) : ∃ a b, T.cell a=T.cell v ∧ T.cell b=z.val ∧ G.Adj a b :=
    ((T.quotient.mem_neighborFinset ..).mp z.property).2
  choose a b ca cb edge using witness
  have outside (z : S) : T.cell v≠z.val := ((T.quotient.mem_neighborFinset ..).mp z.property).1
  suffices bound : Fintype.card S ≤ 3 by
    simp only [S,Fintype.card_coe,card_neighborFinset_eq_degree] at bound
    omega
  by_cases proper : T.proper v
  · obtain ⟨u,uv,une⟩ := proper
    obtain ⟨t,tv,tne,tu,vt,_⟩ := T.third uv.symm une.symm
    let trio : Finset V := {v,u,t}
    have inside (x : V) (hx : T.cell x=T.cell v) : x ∈ trio := by
      by_contra non
      have ne : x≠v ∧ x≠u ∧ x≠t := by simpa [trio] using non
      exact bad (square (T.inside uv.symm une.symm) (T.inside (uv.trans hx.symm) (Ne.symm ne.2.1))
        (T.inside (hx.trans tv.symm) ne.2.2) vt.symm tu.symm ne.1)
    have proper' (z : S) : T.proper (a z) := by
      by_cases eq : a z=v
      · exact ⟨u,uv.trans (ca z).symm,eq ▸ une⟩
      · exact ⟨v,(ca z).symm,Ne.symm eq⟩
    have inj : Function.Injective a := by
      intro x y same
      by_contra diff
      have high := T.large_port (proper' x) (edge x) (same ▸ edge y)
        (by rw [ca,cb]; exact outside x) (by rw [ca,cb]; exact outside y)
        (fun e => diff (Subtype.ext (((cb x).symm.trans (congrArg T.cell e)).trans (cb y))))
      rw [cubic] at high; omega
    have bound := card_le_card_of_injOn a (fun z (_ : z ∈ univ) => inside (a z) (ca z)) inj.injOn
    simpa [trio,Ne.symm une,Ne.symm tne,Ne.symm tu] using bound
  · have eq (z : S) : a z=v := by by_contra ne; exact proper ⟨a z,ca z,ne⟩
    have inj : Function.Injective b := fun _ _ e => Subtype.ext (((cb _).symm.trans (congrArg T.cell e)).trans (cb _))
    have inc (z : S) (_ : z ∈ univ) : b z ∈ G.neighborFinset v :=
      (G.mem_neighborFinset ..).mpr (eq z ▸ edge z)
    simpa [cubic] using card_le_card_of_injOn b inc inj.injOn

end Erdos64.TriangleQuotient
end

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The edge ab is contained in a triangle. -/
def TriangleEdge (G : SimpleGraph V) (a b : V) :=
  G.Adj a b ∧ ∃ c, G.Adj a c ∧ G.Adj b c

theorem TriangleEdge.symm {a b : V} (h : TriangleEdge G a b) : TriangleEdge G b a := by
  obtain ⟨ab,c,ac,bc⟩ := h
  exact ⟨ab.symm,c,bc,ac⟩

private theorem two_triangle_neighbours [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ a, G.degree a=3) (bad : ¬HasDyadic G) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (ad : TriangleEdge G a d) :
    d=b ∨ d=c := by
  classical
  by_contra! ne
  obtain ⟨u,au,no⟩ := odd_vertex_edge G bad (v:=a) (by rw [cubic]; decide)
  have outside {v : V} (t : TriangleEdge G a v) : v≠u := by
    rintro rfl
    obtain ⟨_,x,ax,ux⟩ := t
    exact no x ax ux
  let f := fourDistinct (a:=b) (b:=c) (c:=d) (d:=u) bc.ne (Ne.symm ne.1)
    (outside ⟨ab,c,ac,bc⟩) (Ne.symm ne.2) (outside ⟨ac,b,ab,bc.symm⟩) (outside ad)
  have sub : ∀ t ∈ univ, f t ∈ G.neighborFinset a := by
    intro t _
    apply (G.mem_neighborFinset ..).mpr
    fin_cases t
    · exact ab
    · exact ac
    · exact ad.1
    · exact au
  have bound := card_le_card_of_injOn f sub f.injective.injOn
  simp [cubic] at bound

/-- In a square-free cubic graph, belonging to a common triangle partitions
the vertices into disjoint triangles and individual uncovered vertices. -/
def trianglePartition [Fintype V] [DecidableRel G.Adj] (cubic : ∀ a, G.degree a=3)
    (bad : ¬ HasDyadic G) : Setoid V where
  r a b := a=b ∨ TriangleEdge G a b
  iseqv := {
    refl := fun _ => Or.inl rfl
    symm := fun h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
    trans := by
      intro a b c h k
      rcases h with rfl|⟨ab,x,ax,bx⟩
      · exact k
      rcases k with rfl|bc
      · exact Or.inr ⟨ab,x,ax,bx⟩
      rcases two_triangle_neighbours cubic bad ab.symm bx ax bc with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨ax,b,ab,bx.symm⟩ }

def canonicalCells [Fintype V] [DecidableRel G.Adj] (cubic : ∀ a, G.degree a=3)
    (bad : ¬HasDyadic G) : Cells G (Quotient (trianglePartition cubic bad)) where
  cell := Quotient.mk _
  onto := Quotient.mk_surjective
  inside := fun eq ne =>
    ((show _ = _ ∨ TriangleEdge G _ _ from Quotient.exact eq).resolve_left ne).1
  third := by
    intro a b same ne
    obtain ⟨ab,c,ac,bc⟩ := (show a=b ∨ TriangleEdge G a b from Quotient.exact same).resolve_left ne
    exact ⟨c,Quotient.sound (show c=a ∨ TriangleEdge G c a from Or.inr ⟨ac.symm,b,bc.symm,ab⟩),
      ac.ne.symm,bc.ne.symm,ac,bc.symm⟩

theorem canonical_proper [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ a, G.degree a=3) (bad : ¬HasDyadic G) (v : V) :
    (canonicalCells cubic bad).proper v ↔ ∃ x, TriangleEdge G v x := by
  constructor
  · rintro ⟨x,eq,ne⟩
    exact ⟨x,((show x=v ∨ TriangleEdge G x v from Quotient.exact eq).resolve_left ne).symm⟩
  · rintro ⟨x,e⟩
    exact ⟨x,Quotient.sound (show x=v ∨ TriangleEdge G x v from Or.inr e.symm),e.1.ne.symm⟩

/-- In a cubic counterexample of smallest order among cubic counterexamples, there is an edge
whose endpoints both belong to no triangle. -/
theorem minimal_cubic_uncovered_edge [Fintype V] [DecidableRel G.Adj]
    (cubic : ∀ a, G.degree a=3) (hd : 3≤G.minDegree) (bad : ¬HasDyadic G)
    (smaller : ∀ (W : Type u) (Q : SimpleGraph W) [Fintype W] [DecidableRel Q.Adj],
      Fintype.card W < Fintype.card V → 3≤Q.minDegree → (∀ w, Q.degree w=3) → HasDyadic Q) :
    ∃ a b, G.Adj a b ∧ (∀ x, ¬TriangleEdge G a x) ∧ (∀ x, ¬TriangleEdge G b x) := by
  classical
  have : Nonempty V := by
    rcases isEmpty_or_nonempty V with e|e
    · have := G.minDegree_of_subsingleton; omega
    · exact e
  let T := canonicalCells cubic bad
  let W := Quotient (trianglePartition cubic bad)
  let : Fintype W := Fintype.ofFinite W
  have : Nonempty W := ‹Nonempty V›.map T.cell
  by_contra! failure
  have cover {a b : V} (ab : G.Adj a b) : T.proper a ∨ T.proper b := by
    by_cases t : ∃ x, TriangleEdge G a x
    · exact Or.inl ((canonical_proper cubic bad a).mpr t)
    · exact Or.inr ((canonical_proper cubic bad b).mpr (failure a b ab (fun x e => t ⟨x,e⟩)))
  let v := Classical.choice ‹Nonempty V›
  obtain ⟨y,vy⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [cubic]; decide)
  have witness : ∃ u, T.proper u := (cover vy).elim (fun h => ⟨v,h⟩) (fun h => ⟨y,h⟩)
  obtain ⟨u,x,eq,ne⟩ := witness
  have lt : Fintype.card W < Fintype.card V :=
    Fintype.card_lt_of_surjective_not_injective T.cell T.onto (fun inj => ne (inj eq))
  have crit {a b : V} (ab : G.Adj a b) (_ : T.cell a≠T.cell b) :
      (T.proper a ∧ G.degree a=3) ∨ (T.proper b ∧ G.degree b=3) :=
    (cover ab).imp (fun p => ⟨p,cubic a⟩) (fun p => ⟨p,cubic b⟩)
  obtain ⟨dq,low,no⟩ := T.descend hd bad crit
  let : DecidableRel T.quotient.Adj := dq
  exact no (@smaller W T.quotient _ dq lt low (T.quotient_cubic hd cubic bad))

/-- To settle the cubic branch it suffices to force a power-of-two cycle in
cubic graphs with an edge whose endpoints are both outside every triangle. -/
theorem suffices_cubic_uncovered_edge
    (hard : ∀ (U : Type u) (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj],
      3≤J.minDegree → (∀ v, J.degree v=3) →
      (∃ a b, J.Adj a b ∧ (∀ x, ¬TriangleEdge J a x) ∧ (∀ x, ¬TriangleEdge J b x)) → HasDyadic J) :
    ∀ (U : Type u) (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj],
      Nonempty U → (∀ v, J.degree v=3) → HasDyadic J := by
  suffices allN : ∀ (n : ℕ) (U : Type u) (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj],
      Fintype.card U=n → 3≤J.minDegree → (∀ v, J.degree v=3) → HasDyadic J by
    intro U J _ _ nonempty cubic
    exact allN _ U J rfl (J.le_minDegree_of_forall_le_degree _ (fun v => (cubic v).ge)) cubic
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U J _ _ size hd cubic
    by_contra bad
    exact bad (hard _ J hd cubic (minimal_cubic_uncovered_edge cubic hd bad
      (fun W Q _ _ lt low degrees => ih _ (size ▸ lt) W Q rfl low degrees)))

end Erdos64.TriangleQuotient
end
