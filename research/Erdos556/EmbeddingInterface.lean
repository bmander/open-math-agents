import research.Erdos556.SixCutPartition
import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R1

open Finset SimpleGraph Filter
namespace Erdos556.FourBlockSizes

def publishedCuts : List (Fin 3 × Finset (Fin 4) × Finset (Fin 4)) :=
  [(0,{0},{1}),(0,{2},{3}),(1,{0},{3}),(1,{1},{2}),(2,{0},{2}),(2,{1},{3})]

def PublishedDensity {V : Type*} [Fintype V] (G : Fin 3 → SimpleGraph V) (f : V → Fin 4) (δ : ℝ) : Prop :=
  ∀ k S T, (k,S,T) ∈ publishedCuts →
    (1-δ)*Nat.card {x // f x ∈ S}*Nat.card {x // f x ∈ T} ≤
      (Nat.card {p : V × V // f p.1 ∈ S ∧ f p.2 ∈ T ∧ (G k).Adj p.1 p.2}:ℝ)

def namedBlocks : Equiv.Perm (Fin 4) := Equiv.swap 0 3
def namedColours : Equiv.Perm (Fin 3) := Equiv.swap 0 1

theorem recolour {V : Type*} (c : Fin 3 → SimpleGraph V) (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (σ : Equiv.Perm (Fin 3)) : (⊤ : SimpleGraph V).IsEdgeColouring (fun i => c (σ i)) :=
  ⟨hc.1.trans (σ.surjective.iSup_comp c).symm, fun i j ne => hc.2 _ _ (σ.injective.ne ne)⟩

theorem card_label {V : Type*} [Fintype V] (f : V → Fin 4) (i : Fin 4) :
    Nat.card {x // namedBlocks (f x) = i} = (univ.filter (fun x => f x = namedBlocks i)).card := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card; ext x; simp only [mem_filter,mem_univ,true_and]
  exact namedBlocks.apply_eq_iff_eq_symm_apply

private theorem rows_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (Rel.interedges G.Adj A B).card = ∑ x ∈ A, (B.filter (G.Adj x)).card := by
  rw [Rel.interedges_eq_biUnion,card_biUnion]
  · simp
  · intro x _ y _ ne
    rw [Function.onFun,Finset.disjoint_left]
    intro e he hf
    obtain ⟨z,_,rfl⟩ := mem_map.mp he
    obtain ⟨_,_,eq⟩ := mem_map.mp hf
    exact ne (congrArg Prod.fst eq).symm

theorem published_density {V : Type*} [Fintype V] [DecidableEq V] (c : Fin 3 → SimpleGraph V)
    [∀ i, DecidableRel (c i).Adj] (f : V → Fin 4) (σ : Equiv.Perm (Fin 3)) {δ : ℝ}
    (cuts : ∀ a b : Fin 4, a < b →
      let W := fun j => univ.filter (fun x => f x=j)
      (1-δ)*((W b).card:ℝ)*(W a).card ≤ ∑ x ∈ W b, (((W a).filter ((c (σ (cutSlot a b))).Adj x)).card:ℝ)) :
    PublishedDensity (fun i => c (σ (namedColours i))) (fun x => namedBlocks (f x)) δ := by
  classical
  let W := fun j : Fin 4 => univ.filter (fun x => f x=j)
  let K := fun i => c (σ i)
  have symmetry (i : Fin 3) (a b : Fin 4) :
      (Rel.interedges (K i).Adj (W a) (W b)).card = (Rel.interedges (K i).Adj (W b) (W a)).card :=
    by
      letI : Std.Symm (K i).Adj := (K i).symm
      exact Rel.card_interedges_comm (r := (K i).Adj) _ _
  have oriented (i : Fin 3) (a b : Fin 4) (ab : a ≠ b)
      (slot : namedColours i = cutSlot (min a b) (max a b)) :
      (1-δ)*((W a).card:ℝ)*(W b).card ≤ ((Rel.interedges (K (namedColours i)).Adj (W a) (W b)).card:ℝ) := by
    rcases lt_or_gt_of_ne ab with h | h
    · rw [min_eq_left h.le,max_eq_right h.le] at slot
      rw [slot,symmetry,rows_eq,Nat.cast_sum]
      simpa only [W,K,mul_right_comm] using cuts a b h
    · rw [min_eq_right h.le,max_eq_left h.le] at slot
      rw [slot,rows_eq,Nat.cast_sum]
      exact cuts b a h
  intro i S T h
  have single (a b : Fin 4) (ne : namedBlocks a ≠ namedBlocks b)
      (color : namedColours i = cutSlot (min (namedBlocks a) (namedBlocks b)) (max (namedBlocks a) (namedBlocks b))) :
      (1-δ)*Nat.card {x // namedBlocks (f x) ∈ ({a}:Finset (Fin 4))}*
        Nat.card {x // namedBlocks (f x) ∈ ({b}:Finset (Fin 4))} ≤
      (Nat.card {p : V × V // namedBlocks (f p.1) ∈ ({a}:Finset (Fin 4)) ∧
        namedBlocks (f p.2) ∈ ({b}:Finset (Fin 4)) ∧ (K (namedColours i)).Adj p.1 p.2}:ℝ) := by
    simp only [mem_singleton,card_label]
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    have eq : univ.filter (fun p : V × V => namedBlocks (f p.1) = a ∧ namedBlocks (f p.2) = b ∧
          (K (namedColours i)).Adj p.1 p.2) =
        Rel.interedges (K (namedColours i)).Adj (W (namedBlocks a)) (W (namedBlocks b)) := by
      ext p
      simp only [Rel.mem_interedges_iff,W,mem_filter,mem_univ,true_and]
      rw [namedBlocks.apply_eq_iff_eq_symm_apply,namedBlocks.apply_eq_iff_eq_symm_apply (y := b)]
      rfl
    rw [eq]
    exact oriented i _ _ ne color
  simp only [publishedCuts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    apply single <;> decide

end Erdos556.FourBlockSizes
