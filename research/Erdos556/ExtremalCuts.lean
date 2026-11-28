import research.Erdos556.HostTransfer
import research.Erdos556.ExtremalSizes

open Finset SimpleGraph
open Erdos556.ConnectedCuts Erdos556.StabilityTransfer Erdos556.ThreeBlock
open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1
namespace Erdos556.FourBlockSizes

/-- Transfer an exclusive cut to host vertices after assigning exceptional
clusters to its larger side. The small side need have only e clusters. Thus
the bound also applies when the smallest extremal class shrinks with the
precision. The factor four accounts for unequal cluster sizes. -/
theorem host_density_of_exclusive_cut {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj] (hc : (⊤ : SimpleGraph V).IsEdgeColouring c)
    (P : Finpartition (univ : Finset V)) (idx : I ≃ P.parts) (equip : P.IsEquipartition)
    (η τ : ℝ) (hτ : 0 ≤ τ) (Q e d : ℕ) (qpos : 0 < Q) (epos : 0 < e) (de : d ≤ e)
    (X Y C : Finset I) (i : Fin 3) (sep : Disjoint X Y)
    (E : Finset (I × I)) (err : E.card < (d+1)*(d+1))
    (cover : ∀ x y, x ≠ y → (x,y) ∉ E → ∃ j, (palette c (fun u => (idx u).val) η τ j).Adj x y)
    (pure : exclusive (palette c (fun u => (idx u).val) η τ) i X Y)
    (smallSide : e ≤ X.card) (largeSide : Q ≤ 2*C.card) (excess : (C \ Y).card ≤ 2*e) :
    let emb := idx.toEmbedding.trans (Function.Embedding.subtype _)
    let U := (C.map emb).sup id
    let W := (X.map emb).sup id
    (1-4*(12*(e:ℝ)/Q+2*τ))*(U.card:ℝ)*W.card ≤ ∑ x ∈ U, ((W.filter ((c i).Adj x)).card:ℝ) := by
  classical
  let p := fun u => (idx u).val
  let emb : I ↪ Finset V := idx.toEmbedding.trans (Function.Embedding.subtype _)
  have ne (u) : (p u).Nonempty := P.nonempty_of_mem_parts (idx u).property
  have dis : Pairwise fun u v => Disjoint (p u) (p v) := fun u v h =>
    P.disjoint (idx u).property (idx v).property (fun eq => h (idx.injective (Subtype.ext eq)))
  have ee := Nat.mul_le_mul (show d+1 ≤ 2*e by omega) (show d+1 ≤ 2*X.card by omega)
  have ex := Nat.mul_le_mul_right X.card excess
  have cost : E.card+(C \ Y).card*X.card ≤ 6*e*X.card := by nlinarith only [err.le,ee,ex]
  have rq : (0:ℝ) < Q := by exact_mod_cast qpos
  have hl : (Q:ℝ) ≤ 2*C.card := by exact_mod_cast largeSide
  have budget : ((E.card+(C \ Y).card*X.card:ℕ):ℝ) ≤ 12*(e:ℝ)/Q*C.card*X.card := by
    calc
      _ ≤ 6*(e:ℝ)*X.card := by exact_mod_cast cost
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_mul_eq_mul_div,le_div_iff₀ rq]
        nlinarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (e:ℝ))]
  have cluster := enlarged_cut_density c hc p ne dis η τ _ hτ i X Y C sep pure E cover budget
  have sub (A : Finset I) : A.map emb ⊆ P.parts := by
    rintro _ hm; obtain ⟨v,_,rfl⟩ := mem_map.mp hm; exact (idx v).property
  let w := (Fintype.card V)/P.parts.card
  have sizes (A) (hA : A ∈ P.parts) : w ≤ A.card ∧ A.card ≤ 2*w := by
    have wp : 0 < w := Nat.div_pos (by simpa using P.card_parts_le_card) (card_pos.mpr ⟨_,hA⟩)
    have lo : w ≤ A.card := by simpa [w] using equip.average_le_card_part hA
    have hi : A.card ≤ w+1 := by simpa [w] using equip.card_part_le_average_add_one hA
    omega
  apply lift_density P _ (sub C) (sub X) sizes (by positivity)
  have eq : 4*(12*(e:ℝ)/Q+2*τ)/4 = 12*(e:ℝ)/Q+2*τ := by ring
  rw [eq,card_map,card_map]
  simpa only [sum_product,sum_map,Function.Embedding.trans_apply,Equiv.coe_toEmbedding,
    Function.Embedding.coe_subtype,emb,p] using cluster

end Erdos556.FourBlockSizes
