import GapLanguageIsoData.Article

namespace GapLanguageIsoData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro e f rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro e f rfl
  rfl⟩

end GapLanguageIsoData.Proofs
