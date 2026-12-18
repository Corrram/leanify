import GapSheafPresentationIndicesData.Article

namespace GapSheafPresentationIndicesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro g
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro r
  exact ⟨(r.1.1.2.presentation r.1.2).generators⟩⟩

end GapSheafPresentationIndicesData.Proofs
