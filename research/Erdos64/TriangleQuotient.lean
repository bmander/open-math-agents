import research.Erdos64.TrianglePacking

/-!
# Counterexamples admitting a triangle factor

Any counterexample with a partition into triangles gives a counterexample
on one third as many vertices. Delete only cross-edges with two high-degree
ends before contracting each triangle. This allows arbitrary vertex degrees.
The induced finite-order bounds are stated as unconditional implications
from any verified bound on the quotient.

The interval [2n,3n] in the cubic case formalizes Corollary 7 of Salehi
Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak, *On the Erdős-Gyárfás
conjecture in claw-free graphs*, https://doi.org/10.7151/dmgt.1732 .
The deletion degree calculation adapts the project's R2 by @zarnab222-dev.
Formalization by @bmander.
-/

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u

structure Factor {V : Type u} (G : SimpleGraph V) (W : Type u) where
  coords : V ≃ W × Fin 3
  clique : ∀ (w : W) (i j : Fin 3), i ≠ j → G.Adj (coords.symm (w,i)) (coords.symm (w,j))

variable {V W : Type u} {G : SimpleGraph V}

def Factor.vertex (T : Factor G W) (w : W) (i : Fin 3) := T.coords.symm (w,i)

def Factor.cell (T : Factor G W) (v : V) := (T.coords v).1

@[simp] theorem Factor.cell_vertex (T : Factor G W) (w : W) (i : Fin 3) :
    T.cell (T.vertex w i)=w := by simp [Factor.cell,Factor.vertex]

theorem Factor.third (T : Factor G W) {a b : V} (same : T.cell a=T.cell b) (ne : a≠b) :
    ∃ c, T.cell c=T.cell a ∧ c≠a ∧ c≠b ∧ G.Adj a c ∧ G.Adj c b := by
  obtain ⟨⟨x,i⟩,rfl⟩ := T.coords.symm.surjective a
  obtain ⟨⟨y,j⟩,rfl⟩ := T.coords.symm.surjective b
  simp [Factor.cell] at same
  subst y
  have ij : i≠j := fun e => ne (e ▸ rfl)
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3, k≠i ∧ k≠j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨T.vertex x k,by simp [Factor.cell,Factor.vertex],?_,?_,T.clique _ _ _ ki.symm,T.clique _ _ _ kj⟩
  · exact fun e => ki (congrArg Prod.snd (T.coords.symm.injective e))
  · exact fun e => kj (congrArg Prod.snd (T.coords.symm.injective e))

theorem Factor.inside (T : Factor G W) {a b : V} (same : T.cell a=T.cell b) (ne : a≠b) :
    G.Adj a b := by
  obtain ⟨⟨x,i⟩,rfl⟩ := T.coords.symm.surjective a
  obtain ⟨⟨y,j⟩,rfl⟩ := T.coords.symm.surjective b
  simp [Factor.cell] at same
  subst y
  exact T.clique x i j (fun e => ne (e ▸ rfl))

def Factor.cells (T : Factor G W) : Cells G W where
  cell := T.cell
  onto w := ⟨T.vertex w 0,by simp⟩
  inside := T.inside
  third := T.third

theorem Factor.proper (T : Factor G W) (v : V) : T.cells.proper v := by
  obtain ⟨⟨w,i⟩,rfl⟩ := T.coords.symm.surjective v
  obtain ⟨j,ne⟩ : ∃ j : Fin 3, j≠i := by fin_cases i <;> decide
  exact ⟨T.vertex w j,by simp [Factor.cells,Factor.cell,Factor.vertex],
    fun e => ne (congrArg Prod.snd (T.coords.symm.injective e))⟩

abbrev Factor.quotient (T : Factor G W) := T.cells.quotient

theorem Factor.quotient_minDegree [Fintype V] [Fintype W] [Nonempty W] [DecidableRel G.Adj]
    (T : Factor G W) [DecidableRel T.quotient.Adj] (hd : 3≤G.minDegree) (bad : ¬HasDyadic G) :
    3≤T.quotient.minDegree := T.cells.minimum hd bad

theorem Factor.large_port [Fintype V] [DecidableRel G.Adj] (T : Factor G W) {v x y : V}
    (vx : G.Adj v x) (vy : G.Adj v y) (nx : T.cell v≠T.cell x) (ny : T.cell v≠T.cell y)
    (xy : x≠y) : 4 ≤ G.degree v :=
  T.cells.large_port (T.proper v) vx vy nx ny xy

theorem Factor.double_cycle [Fintype V] [DecidableRel G.Adj] (T : Factor G W)
    (critical : ∀ {x y}, G.Adj x y → T.cell x≠T.cell y → G.degree x=3 ∨ G.degree y=3)
    {m : ℕ} (hm : 2≤m) (cycle : cycleGraph (2*m) ⊑ T.quotient) :
    cycleGraph (4*m) ⊑ G :=
  T.cells.double_cycle (fun {x y} e ne => (critical e ne).imp
    (fun d => ⟨T.proper x,d⟩) (fun d => ⟨T.proper y,d⟩)) hm cycle

end Erdos64.TriangleQuotient
end

section
open SimpleGraph Finset
open scoped Sym2
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

theorem Factor.lift_power [Fintype V] [DecidableRel G.Adj] (T : Factor G W)
    (critical : ∀ {x y}, G.Adj x y → T.cell x≠T.cell y → G.degree x=3 ∨ G.degree y=3)
    (power : HasDyadic T.quotient) : HasDyadic G := by
  obtain ⟨k,w,p,hk,cycle,len⟩ := power
  obtain ⟨r,rfl⟩ : ∃ r, k=r+1 := ⟨k-1,by omega⟩
  have hm : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤r)
  have downstairs : cycleGraph (2*2^r) ⊑ T.quotient :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨w,p,cycle,by simpa [pow_succ,Nat.mul_comm] using len⟩
  obtain ⟨v,c,hc,hl⟩ := (cycleGraph_isContained_iff (by omega : 3≤4*2^r)).mp
    (T.double_cycle critical hm downstairs)
  exact ⟨r+2,v,c,by omega,hc,by rw [hl,pow_succ,pow_succ]; omega⟩

theorem nonempty_of_degree [Fintype V] [DecidableRel G.Adj] (hd : 3≤G.minDegree) : Nonempty V := by
  rcases isEmpty_or_nonempty V with e|e
  · have := G.minDegree_of_subsingleton
    omega
  · exact e

-- The degree calculation adapts the project's R2 single-edge deletion lemma.
private theorem delete_min [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {a b : V} (minimum : 3 ≤ G.minDegree) (adj : G.Adj a b)
    (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a,b)}).minDegree := by
  let H := G.deleteEdges {s(a,b)}
  have : Nonempty V := ⟨a⟩
  apply H.le_minDegree_of_forall_le_degree
  intro v
  have changeRow : H.neighborFinset v =
      if v = a then (G.neighborFinset v).erase b else
      if v = b then (G.neighborFinset v).erase a else G.neighborFinset v := by
    ext z
    split_ifs <;> simp only [H,mem_neighborFinset,deleteEdges_adj,Set.mem_singleton_iff,
      Sym2.eq_iff,mem_erase] <;> grind
  change 3 ≤ (H.neighborFinset v).card
  rw [changeRow]
  split_ifs with va vb
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset a b).mpr adj),card_neighborFinset_eq_degree]
    omega
  · subst v
    rw [card_erase_of_mem ((G.mem_neighborFinset b a).mpr adj.symm),card_neighborFinset_eq_degree]
    omega
  · exact minimum.trans (G.minDegree_le_degree v)

/-- Any counterexample with a triangle factor yields a counterexample on exactly
one third as many vertices. Only edges between different triangles are pruned. -/
theorem Factor.descend [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Factor G W) (hd : 3≤G.minDegree) (bad : ¬HasDyadic G) :
    ∃ (Q : SimpleGraph W) (dq : DecidableRel Q.Adj), 3 ≤ @SimpleGraph.minDegree W Q _ dq ∧ ¬HasDyadic Q := by
  classical
  have : Nonempty W := (nonempty_of_degree hd).map T.cell
  suffices aux : ∀ n (J : SimpleGraph V) [DecidableRel J.Adj] (F : Factor J W),
      J.edgeFinset.card=n → 3≤J.minDegree → ¬HasDyadic J →
      ∃ (Q : SimpleGraph W) (dq : DecidableRel Q.Adj), 3 ≤ @SimpleGraph.minDegree W Q _ dq ∧ ¬HasDyadic Q by
    exact aux _ G T rfl hd bad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J inst F count minJ badJ
    by_cases crit : ∀ {x y}, J.Adj x y → F.cell x≠F.cell y → J.degree x=3 ∨ J.degree y=3
    · exact ⟨F.quotient,inferInstance,F.quotient_minDegree minJ badJ,fun h => badJ (F.lift_power crit h)⟩
    push Not at crit
    obtain ⟨a,b,ab,diff,ha,hb⟩ := crit
    have da := minJ.trans (J.minDegree_le_degree a)
    have db := minJ.trans (J.minDegree_le_degree b)
    let H := J.deleteEdges {s(a,b)}
    let F' : Factor H W := ⟨F.coords,by
      intro w i j ij
      rw [show H=J.deleteEdges {s(a,b)} from rfl,deleteEdges_adj]
      refine ⟨F.clique w i j ij,?_⟩
      change s(F.vertex w i,F.vertex w j) ≠ s(a,b)
      intro e
      rcases Sym2.eq_iff.mp e with ⟨e1,e2⟩|⟨e1,e2⟩
      · apply diff
        rw [←e1,←e2]; simp
      · apply diff
        rw [←e1,←e2]; simp⟩
    have reduced : H.edgeFinset = J.edgeFinset.erase s(a,b) := by
      ext e
      simp [H,edgeSet_deleteEdges,and_comm]
    have lt : H.edgeFinset.card < n := by
      rw [←count,reduced]
      exact card_erase_lt_of_mem (J.mem_edgeFinset.mpr ab)
    apply ih _ lt H F' rfl (delete_min minJ ab (by omega) (by omega))
    rintro ⟨k,v,c,hk,hc,hl⟩
    let sub : H≤J := J.deleteEdges_le _
    exact badJ ⟨k,v,c.mapLe sub,hk,hc.mapLe sub,by simpa using hl⟩

theorem Factor.card_eq [Fintype V] [Fintype W] (T : Factor G W) :
    Fintype.card V = 3 * Fintype.card W := by
  simpa [Fintype.card_prod,Nat.mul_comm] using Fintype.card_congr T.coords

theorem Factor.excluded_at_minimum [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Factor G W) (hd : 3≤G.minDegree)
    (smaller : ∀ (U : Type u) (Q : SimpleGraph U) [Fintype U] [DecidableRel Q.Adj],
      Fintype.card U < Fintype.card V → 3≤Q.minDegree → HasDyadic Q) : HasDyadic G := by
  by_contra bad
  obtain ⟨Q,dq,low,no⟩ := T.descend hd bad
  have : Nonempty W := (nonempty_of_degree hd).map T.cell
  have pos : 0 < Fintype.card W := Fintype.card_pos
  exact no (smaller W Q (by rw [T.card_eq]; omega) low)

end Erdos64.TriangleQuotient
end

section
open SimpleGraph Finset
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

theorem Factor.quotient_cubic [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Factor G W) [DecidableRel T.quotient.Adj] (hd : 3≤G.minDegree)
    (cubic : ∀ a, G.degree a=3) (bad : ¬HasDyadic G) (w : W) : T.quotient.degree w=3 := T.cells.quotient_cubic hd cubic bad w

/-- Uniform finite-order results on unrestricted graphs transfer to three
times their order for graphs admitting a triangle factor. -/
theorem Factor.transfer_bound [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Factor G W) {N : ℕ} (base : ∀ (U : Type u) (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj],
      Fintype.card U ≤ N → 3≤J.minDegree → HasDyadic J)
    (size : Fintype.card V ≤ 3*N) (hd : 3≤G.minDegree) : HasDyadic G := by
  by_contra bad
  obtain ⟨Q,dq,low,no⟩ := T.descend hd bad
  exact no (base _ Q (by rw [T.card_eq] at size; omega) low)

/-- Cubic graphs can use the stronger finite-order bound for cubic quotients. -/
theorem Factor.transfer_cubic_bound [Fintype V] [Fintype W] [DecidableRel G.Adj]
    (T : Factor G W) {N : ℕ} (base : ∀ (U : Type u) (J : SimpleGraph U) [Fintype U] [DecidableRel J.Adj],
      Fintype.card U ≤ N → 3≤J.minDegree → (∀ u, J.degree u=3) → HasDyadic J)
    (size : Fintype.card V ≤ 3*N) (hd : 3≤G.minDegree) (cubic : ∀ a, G.degree a=3) : HasDyadic G := by
  classical
  by_contra bad
  have : Nonempty W := (nonempty_of_degree hd).map T.cell
  have power := base _ T.quotient (by rw [T.card_eq] at size; omega)
    (T.quotient_minDegree hd bad) (T.quotient_cubic hd cubic bad)
  exact bad (T.lift_power (fun {x _} _ _ => Or.inl (cubic x)) power)

end Erdos64.TriangleQuotient
end

section
open SimpleGraph
namespace Erdos64.TriangleQuotient
open EdgeContraction
universe u
variable {V W : Type u} {G : SimpleGraph V}

/-- Select the long traversal in the first r triangles of a cubic expansion.
This is the [2n,3n] interval from Salehi Nowbandegani et al.’s
triangle-expansion argument. -/
theorem Factor.cubic_interval [Fintype V] [DecidableRel G.Adj] (T : Factor G W)
    (cubic : ∀ a, G.degree a=3) {n r : ℕ} (hn : 3≤n) (hr : r≤n)
    (cycle : cycleGraph n ⊑ T.quotient) : cycleGraph (2*n+r) ⊑ G := by
  classical
  let : NeZero n := ⟨by omega⟩
  let : NeZero (2*n+r) := ⟨by omega⟩
  obtain ⟨f⟩ := cycle
  have steps (i : Fin n) : T.quotient.Adj (f i) (f (i+1)) := by
    apply f.toHom.map_adj
    apply (cycle_adj_any (by omega)).mpr
    right
    abel
  choose out dest h₁ h₂ crossing using fun i => (steps i).2
  have hout (i : Fin n) : T.cell (out i)=f i := h₁ i
  have hdest (i : Fin n) : T.cell (dest i)=f (i+1) := h₂ i
  let enter (i : Fin n) := dest (i-1)
  have entering (i : Fin n) : T.cell (enter i)=f i := by simp [enter,hdest]
  have bridge (i : Fin n) : G.Adj (out i) (enter (i+1)) := by simpa [enter] using crossing i
  have diff (i : Fin n) : enter i≠out i := by
    intro one
    have beforeAfter : i-1≠i+1 := by
      intro e
      have h : i=(i+1)+1 := by simpa using congrArg (fun j : Fin n => j+1) e
      have v := congrArg Fin.val h
      simp only [advance] at v
      split_ifs at v <;> omega
    have hx : G.Adj (out i) (out (i-1)) := by simpa [one] using (bridge (i-1)).symm
    have hy := bridge i
    have high := T.large_port hx hy (by rw [hout,hout]; simpa using (steps (i-1)).1.symm)
      (by rw [hout,entering]; exact (steps i).1) (fun e => beforeAfter (f.injective
        (show f (i-1)=f (i+1) by simpa only [hout,entering] using congrArg T.cell e)))
    rw [cubic] at high
    omega
  have same (i : Fin n) : T.cell (enter i)=T.cell (out i) := (entering i).trans (hout i).symm
  choose mid whereMid notFirst notLast firstAdj lastAdj using fun i => T.third (same i) (diff i)
  let point (i : Fin n) (s : Fin 3) := ![enter i,mid i,out i] s
  have inCell (i : Fin n) (s : Fin 3) : T.cell (point i s)=f i := by
    fin_cases s
    · exact entering _
    · exact (whereMid _).trans (entering _)
    · exact hout _
  have pointInj (i : Fin n) : Function.Injective (point i) := by
    intro v w eq
    fin_cases v <;> fin_cases w <;> first | rfl | exact False.elim (notFirst _ eq) |
      exact False.elim (notFirst _ eq.symm) | exact False.elim (notLast _ eq) |
      exact False.elim (notLast _ eq.symm) | exact False.elim (diff _ eq) | exact False.elim (diff _ eq.symm)
  let block (j : Fin (2*n+r)) : Fin n :=
    ⟨if j.val<3*r then j.val/3 else (j.val-r)/2,by split <;> omega⟩
  let index (j : Fin (2*n+r)) : Fin 3 :=
    ⟨if j.val<3*r then j.val%3 else 2*((j.val-r)%2),by split <;> omega⟩
  let vertex (j : Fin (2*n+r)) := point (block j) (index j)
  have inj : Function.Injective vertex := by
    intro i j eq
    have sameCell : f (block i)=f (block j) := (inCell ..).symm.trans ((congrArg T.cell eq).trans (inCell ..))
    have blocks := f.injective sameCell
    change point (block i) (index i)=point (block j) (index j) at eq
    rw [blocks] at eq
    have indexEq := congrArg Fin.val (pointInj _ eq)
    have blockEq := congrArg Fin.val blocks
    dsimp [block,index] at blockEq indexEq
    apply Fin.ext
    split_ifs at blockEq indexEq <;> omega
  have adj (j : Fin (2*n+r)) : G.Adj (vertex j) (vertex (j+1)) := by
    by_cases last : index j=2
    · have val : (index j).val=2 := congrArg Fin.val last
      have g : block (j+1)=block j+1 := by
        apply Fin.ext
        simp only [block,advance]
        dsimp [index] at val
        split_ifs at * <;> omega
      have z : index (j+1)=0 := by
        apply Fin.ext
        simp only [index,advance,Fin.val_zero]
        dsimp [index] at val
        split_ifs at * <;> omega
      simp only [vertex,last,z,g]
      exact bridge (block j)
    · have val : (index j).val≠2 := fun e => last (Fin.ext e)
      have g : block (j+1)=block j := by
        apply Fin.ext
        simp only [block,advance]
        dsimp [index] at val
        split_ifs at * <;> omega
      rw [show vertex j=point (block j) (index j) from rfl,
        show vertex (j+1)=point (block (j+1)) (index (j+1)) from rfl,g]
      by_cases long : j.val<3*r
      · have nx : (index (j+1)).val=(index j).val+1 := by
          simp only [index,advance,long,if_true] at *
          split_ifs at * <;> omega
        by_cases z : (index j).val=0
        · rw [show index (j+1)=1 from Fin.ext (by omega),show index j=0 from Fin.ext z]
          exact firstAdj _
        · have bound := (index j).isLt
          rw [show index (j+1)=2 from Fin.ext (by omega),show index j=1 from Fin.ext (by omega)]
          exact lastAdj _
      · have z : index j=0 := by
          apply Fin.ext
          simp only [index,long,if_false,Fin.val_zero] at *
          omega
        have nx : index (j+1)=2 := by
          apply Fin.ext
          simp only [index,advance,long,if_false] at *
          split_ifs at * <;> omega
        rw [z,nx]
        exact T.inside (same _) (diff _)
  refine ⟨⟨⟨vertex,?_⟩,inj⟩⟩
  intro i j edge
  rcases (cycle_adj_any (by omega)).mp edge with e|e
  · have eq : i=j+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
    exact eq ▸ (adj j).symm
  · have eq : j=i+1 := by simpa [add_comm] using (sub_eq_iff_eq_add.mp e)
    exact eq ▸ adj i

/-- A quotient triangle yields an actual eight-cycle, with no restriction on
the order of the original cubic graph. -/
theorem Factor.triangle_gives_eight [Fintype V] [DecidableRel G.Adj] (T : Factor G W)
    (cubic : ∀ a, G.degree a=3) (triangle : cycleGraph 3 ⊑ T.quotient) :
    cycleGraph 8 ⊑ G :=
  T.cubic_interval cubic (r:=2) (by decide) (by decide) triangle

/-- In particular, expanding every vertex of a nonempty cubic graph into a
triangle twice always creates an eight-cycle. A single triangle in the
intermediate graph already suffices. -/
theorem Factor.double_factor_eight [Fintype V] [DecidableRel G.Adj] (T : Factor G W)
    (cubic : ∀ a, G.degree a=3) {Z : Type u} (B : Factor T.quotient Z) (z : Z) :
    cycleGraph 8 ⊑ G := by
  apply T.triangle_gives_eight cubic
  refine ⟨⟨⟨B.vertex z,fun {i j} e => B.clique z i j e.ne⟩,?_⟩⟩
  exact fun _ _ e => congrArg Prod.snd (B.coords.symm.injective e)

end Erdos64.TriangleQuotient
end
