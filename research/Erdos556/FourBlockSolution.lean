import research.Erdos556.FourBlockEndpoint
import research.Erdos556.BalancedEmbedding
import research.Erdos556.UnbalancedEmbedding

/-- The six-cut four-block alternative in the exact three-colour even-cycle
stability reduction. A tiny fourth class yields a monochromatic cycle or EC2.
Every other case yields a cycle from the balanced or unbalanced embedding. -/
theorem Erdos556.four_block_solution :
    OMA.R_Erdos556_erdos_556_variants_benevides_skokan_large_even_R2_H1_R2.H3 :=
  Erdos556.FourBlockSizes.four_block_endpoint_of_embeddings
    Erdos556.balanced_embedding Erdos556.unbalanced_embedding
