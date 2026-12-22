import GapArchimedeanConvexBodies.Article

namespace GapArchimedeanConvexBodies.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,f⟩
  exact NumberField.mixedEmbedding.convexBodyLT_convex R f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨a⟩,f,w⟩
  exact NumberField.mixedEmbedding.convexBodyLT'_convex R f w⟩

end GapArchimedeanConvexBodies.Proofs
