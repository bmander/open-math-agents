import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

open Finset SimpleGraph Filter
open scoped Classical
namespace OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2_H3_R1

/-- An arbitrarily small fourth class yields a cycle or the three-cut host partition. -/
def H1 : Prop := ∀ α : ℝ, 0<α → ∃ J : ℕ, 2 ≤ J ∧ ∀ᶠ H : ℕ in atTop, ∀ η : ℝ, 0<η → η ≤ (1/(H:ℝ))^2 →
    ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    let V := Fin (4*m)
    ∀ (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj], (⊤ : SimpleGraph V).IsEdgeColouring c →
    ∀ P : Finpartition (univ : Finset V), P.IsEquipartition → H*H ≤ P.parts.card → P.parts.card ≤ B →
    let t := P.parts.card
    ∀ (p : Fin t ≃ P.parts) (R : Fin 3 → SimpleGraph (Fin t)),
    let d := ⌈(1/(H:ℝ))*t⌉₊
    let cut := fun i (A D : Finset (Fin t)) => ∀ x ∈ A, ∀ y ∈ D, ∀ j, (R j).Adj x y → j=i
    (∀ i x y, (R i).Adj x y ↔ x≠y ∧ (∀ j, (c j).IsUniform η (p x) (p y)) ∧ 1/(H:ℝ) ≤ ((c i).edgeDensity (p x) (p y):ℝ)) →
    (∃ E : Finset (Fin t × Fin t), E.card < (d+1)^2 ∧ ∀ x y, x≠y → (x,y) ∉ E → ∃ i, (R i).Adj x y) →
    ((∀ i u, (univ.filter ((R i).Reachable u)).card+t/4≤t) ∧ ∃ (F : Fin 4 → Finset (Fin t)) (σ : Equiv.Perm (Fin 3)),
      Monotone (fun j => (F j).card) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      t≤(∑ j, (F j).card)+2*d ∧ (F 0).card≤t/J+3 ∧ t/4-8*(t/H+3) ≤ (F 1).card ∧
      (∀ i : Fin 3, cut (σ i) (F 3) (F i.castSucc)) ∧
      ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → cut (σ l) (F i.castSucc) (F j.castSucc)) →
    (∃ i, cycleGraph (2*m) ⊑ c i) ∨ ∃ (f : V → Fin 4) (σ : Equiv.Perm (Fin 3)),
      let W := fun j => univ.filter (fun v => f v = j)
      let U := W 0 ∪ W 1
      let dense := fun i (X Y : Finset V) => (1-α)*(X.card:ℝ)*Y.card ≤ ∑ x ∈ X, ((Y.filter ((c (σ i)).Adj x)).card:ℝ)
      (∀ j, (1-α)*m ≤ (W j).card) ∧ dense 0 (W 0) (W 1) ∧ dense 1 (W 2) U ∧ dense 2 (W 3) U

/-- A fourth class of positive fixed proportion yields the desired cycle. -/
def H2 : Prop := ∀ J : ℕ, 2 ≤ J → ∀ᶠ H : ℕ in atTop, ∀ η : ℝ, 0<η → η ≤ (1/(H:ℝ))^2 →
    ∀ B : ℕ, ∀ᶠ m : ℕ in atTop,
    let V := Fin (4*m)
    ∀ (c : Fin 3 → SimpleGraph V) [∀ i, DecidableRel (c i).Adj], (⊤ : SimpleGraph V).IsEdgeColouring c →
    ∀ P : Finpartition (univ : Finset V), P.IsEquipartition → H*H ≤ P.parts.card → P.parts.card ≤ B →
    let t := P.parts.card
    ∀ (p : Fin t ≃ P.parts) (R : Fin 3 → SimpleGraph (Fin t)),
    let d := ⌈(1/(H:ℝ))*t⌉₊
    let e := t/H+3
    let cut := fun i (A D : Finset (Fin t)) => ∀ x ∈ A, ∀ y ∈ D, ∀ j, (R j).Adj x y → j=i
    (∀ i x y, (R i).Adj x y ↔ x≠y ∧ (∀ j, (c j).IsUniform η (p x) (p y)) ∧ 1/(H:ℝ) ≤ ((c i).edgeDensity (p x) (p y):ℝ)) →
    (∃ E : Finset (Fin t × Fin t), E.card < (d+1)^2 ∧ ∀ x y, x≠y → (x,y) ∉ E → ∃ i, (R i).Adj x y) →
    (∃ (F : Fin 4 → Finset (Fin t)) (σ : Equiv.Perm (Fin 3)),
      Monotone (fun j => (F j).card) ∧ Pairwise (fun i j => Disjoint (F i) (F j)) ∧
      t≤(∑ j, (F j).card)+2*d ∧ t/J+3<(F 0).card ∧ 24*e≤(F 0).card ∧ t/4-8*e ≤ (F 1).card ∧ (F 2).card ≤ t/4+2*e ∧
      (∀ i : Fin 3, cut (σ i) (F 3) (F i.castSucc)) ∧
      ∀ i j l : Fin 3, i ≠ j → i ≠ l → j ≠ l → cut (σ l) (F i.castSucc) (F j.castSucc)) →
    ∃ i, cycleGraph (2*m) ⊑ c i

theorem main : H1 → H2 → OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2.H3 := by
  intro tiny large α ha
  obtain ⟨J,hJ,ht⟩ := tiny α ha
  filter_upwards [ht,large J hJ] with H hs hl
  intro η hη prec B
  filter_upwards [hs η hη prec B,hl η hη prec B] with m sm lg
  dsimp only
  intro c dec hc P eq lo hi idx R graph exc input
  obtain ⟨cap,F,σ,ord,dis,cov,minsize,midlo,midhi,half,star,opp⟩ := input
  by_cases small : (F 0).card ≤ P.parts.card/J+3
  · exact sm c hc P eq lo hi idx R graph exc ⟨cap,F,σ,ord,dis,cov,small,midlo,star,opp⟩
  · exact Or.inl (lg c hc P eq lo hi idx R graph exc
      ⟨F,σ,ord,dis,cov,Nat.lt_of_not_ge small,minsize,midlo,midhi,star,opp⟩)

end OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2_H3_R1
