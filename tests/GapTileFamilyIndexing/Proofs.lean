import GapTileFamilyIndexing.Article

namespace GapTileFamilyIndexing.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,h,X,a,I,f⟩
  intro i
  rfl⟩

end GapTileFamilyIndexing.Proofs
