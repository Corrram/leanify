import GapFilterOrderConnections.Article

namespace GapFilterOrderConnections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,F⟩
  exact ⟨fun S => (Filter.giGenerate A).gc S F, fun s => Filter.giPrincipalKer.gc s F⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,F⟩
  exact bind_pure F⟩

end GapFilterOrderConnections.Proofs
