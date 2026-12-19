import GapGraphWalkExtensions.Article

namespace GapGraphWalkExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,u,v,w,h,p⟩
  exact ⟨SimpleGraph.Walk.darts_cons h.down p, SimpleGraph.Walk.length_cons h.down p⟩⟩

end GapGraphWalkExtensions.Proofs
