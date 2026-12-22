import GapLastComponentData.Article

namespace GapLastComponentData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,X,Y,x⟩ y rfl
  rfl⟩

end GapLastComponentData.Proofs
