import GapSymmetricEdgeLabels.Article

namespace GapSymmetricEdgeLabels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,f,⟨h⟩,x,y,⟨a⟩⟩
  exact SimpleGraph.EdgeLabeling.get_mk _ _ x y a⟩

end GapSymmetricEdgeLabels.Proofs
