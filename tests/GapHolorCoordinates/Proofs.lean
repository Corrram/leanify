import GapHolorCoordinates.Article

namespace GapHolorCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b,t⟩
  exact List.take_append_drop a.length t.val⟩

end GapHolorCoordinates.Proofs
