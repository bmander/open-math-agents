import research.Erdos556.BenevidesSkokanLargeEven
import OMAReductions.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2

open Filter SimpleGraph

/-- The independent completion-and-stability argument gives a cycle in every
sufficiently large host. In particular it resolves the large-component branch
of the earlier stability reduction. -/
theorem Erdos556.large_component_from_upper :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2.H2 := by
  obtain ⟨L, upper⟩ := MatchingStability.eventual_four_multiple_upper_of_absorptions
    MatchingStability.ec1_original MatchingStability.ec2_original MatchingStability.ec3_original
  intro α ha
  filter_upwards [] with H
  intro η hη prec B
  filter_upwards [eventually_ge_atTop L] with m hm
  dsimp only
  intro c dec hc P equip lo hi idx R graph exceptional large
  exact Or.inl (upper m hm c hc)
