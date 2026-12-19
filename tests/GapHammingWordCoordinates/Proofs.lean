import GapHammingWordCoordinates.Article

namespace GapHammingWordCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,B,w⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,B,f⟩
  intro w
  rfl⟩

end GapHammingWordCoordinates.Proofs
