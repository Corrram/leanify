import GapProjectionValueData.Article

namespace GapProjectionValueData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro x p rfl
  rfl⟩

end GapProjectionValueData.Proofs
