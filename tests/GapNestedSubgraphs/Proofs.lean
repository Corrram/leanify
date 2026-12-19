import GapNestedSubgraphs.Article

namespace GapNestedSubgraphs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, H, K⟩
  exact congrArg (fun S => (⟨V, G, S⟩ : AmbientSubgraph)) (SimpleGraph.Subgraph.coeSubgraph_restrict_eq (H := H) K)⟩

end GapNestedSubgraphs.Proofs
