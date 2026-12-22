import GapReconstructWalks.Article

namespace GapReconstructWalks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, G, l, h, c⟩
  exact congrArg (fun r => (⟨V, G, r⟩ : VertexWalkList)) (SimpleGraph.Walk.support_ofSupport (G := G) h c)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, G, l, h, c⟩
  exact congrArg (fun r => (⟨V, G, r⟩ : DartWalkList)) (SimpleGraph.Walk.darts_ofDarts (G := G) h c)⟩

end GapReconstructWalks.Proofs
