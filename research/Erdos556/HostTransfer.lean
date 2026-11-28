import research.Erdos556.HostObstructions

open Finset SimpleGraph Filter
open OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R1
open Erdos556.StabilityTransfer
namespace Erdos556.FourBlockSizes

/-- The exact host conclusion used in the project's stability step. -/
def HostEC2 {m : ℕ} (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj] (α : ℝ) : Prop :=
  ∃ (f : Fin (4*m) → Fin 4) (σ : Equiv.Perm (Fin 3)),
    let W := fun j : Fin 4 => univ.filter (fun v => f v = j)
    let U := W 0 ∪ W 1
    let dense := fun (i : Fin 3) (X Y : Finset (Fin (4*m))) =>
      (1-α)*(X.card : ℝ)*Y.card ≤ ∑ x ∈ X, ((Y.filter ((c (σ i)).Adj x)).card : ℝ)
    (∀ j, (1-α)*(m:ℝ) ≤ (W j).card) ∧ dense 0 (W 0) (W 1) ∧ dense 1 (W 2) U ∧ dense 2 (W 3) U

theorem host_of_cluster_ec2 {m : ℕ} (c : Fin 3 → SimpleGraph (Fin (4*m))) [∀ i, DecidableRel (c i).Adj]
    (P : Finpartition (univ : Finset (Fin (4*m)))) (idx : Fin P.parts.card ≃ P.parts)
    (hp : P.IsEquipartition) {q : ℕ} {ε α : ℝ} (ha : 0 ≤ α) (prec : ε ≤ α/4)
    (size : (1-α)*(m:ℝ) ≤ q*(((4*m)/P.parts.card : ℕ):ℝ))
    (blocks : ClusterEC2 c (fun u => (idx u).val) q ε) : HostEC2 c α := by
  classical
  obtain ⟨g,σ,hs,h01,h2,h3⟩ := blocks
  let S := fun j : Fin 4 => univ.filter (fun x => g x = j)
  let emb : Fin P.parts.card ↪ Finset (Fin (4*m)) := idx.toEmbedding.trans (Function.Embedding.subtype _)
  let f := fun v : Fin (4*m) => g (idx.symm ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩)
  let w := (4*m)/P.parts.card
  have partsize (X) (hx : X ∈ P.parts) : w ≤ X.card ∧ X.card ≤ 2*w := by
    have wpos : 0 < w := Nat.div_pos (by simpa using P.card_parts_le_card) (card_pos.mpr ⟨X,hx⟩)
    have lo : w ≤ X.card := by simpa [w] using hp.average_le_card_part hx
    have hi : X.card ≤ w+1 := by simpa [w] using hp.card_part_le_average_add_one hx
    omega
  have sub (A : Finset (Fin P.parts.card)) : A.map emb ⊆ P.parts := by
    rintro _ h; obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact (idx a).property
  have fiber (j : Fin 4) : univ.filter (fun v => f v = j) = ((S j).map emb).sup id := by
    rw [sup_eq_biUnion]
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_biUnion,id_eq]
    constructor
    · intro hv
      let a : P.parts := ⟨P.part v,P.part_mem.mpr (mem_univ _)⟩
      refine ⟨P.part v,mem_map.mpr ⟨idx.symm a,mem_filter.mpr ⟨mem_univ _,hv⟩,?_⟩,P.mem_part (mem_univ _)⟩
      exact congrArg Subtype.val (idx.apply_symm_apply a)
    · rintro ⟨X,hX,hv⟩
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hX
      have eq := P.part_eq_of_mem (idx a).property hv
      have inv : (⟨P.part v,P.part_mem.mpr (mem_univ _)⟩ : P.parts) = idx a := Subtype.ext eq
      simpa only [f,inv,Equiv.symm_apply_apply] using (mem_filter.mp ha).2
  have dense (i : Fin 3) (A B : Finset (Fin P.parts.card))
      (h : ∑ xy ∈ A ×ˢ B, (1-((c (σ i)).edgeDensity (emb xy.1) (emb xy.2):ℝ)) ≤ ε*A.card*B.card) :
      (1-α)*(((A.map emb).sup id).card:ℝ)*((B.map emb).sup id).card ≤
        ∑ x ∈ (A.map emb).sup id, ((((B.map emb).sup id).filter ((c (σ i)).Adj x)).card:ℝ) := by
    apply lift_density P _ (sub A) (sub B) partsize ha
    have sumEq : ∑ xy ∈ (A.map emb) ×ˢ (B.map emb), (1-((c (σ i)).edgeDensity xy.1 xy.2:ℝ)) =
        ∑ xy ∈ A ×ˢ B, (1-((c (σ i)).edgeDensity (emb xy.1) (emb xy.2):ℝ)) := by
      simp [sum_product]
    rw [sumEq,card_map,card_map]
    exact h.trans (by gcongr)
  refine ⟨f,σ,?_⟩
  dsimp only
  simp_rw [fiber]
  have un : ((S 0).map emb).sup id ∪ ((S 1).map emb).sup id = (((S 0 ∪ S 1).map emb).sup id) := by
    rw [map_union]; exact (Finset.sup_union ..).symm
  rw [un]
  refine ⟨?_,dense 0 _ _ h01,dense 1 _ _ h2,dense 2 _ _ h3⟩
  intro j
  have count : ((S j).map emb).card*w ≤ (((S j).map emb).sup id).card := by
    rw [← (P.ofSubset (sub (S j)) rfl).sum_card_parts]
    simpa using (sum_le_sum (s := (S j).map emb) (f := fun _ => w) (g := Finset.card)
      fun x hx => (partsize x (sub (S j) hx)).1)
  rw [card_map] at count
  apply size.trans
  exact_mod_cast (Nat.mul_le_mul_right w (hs j)).trans count

end Erdos556.FourBlockSizes
