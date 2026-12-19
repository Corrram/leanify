import GapModularTranslations.Article

namespace GapModularTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k,f,g,z⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k,f,g,z⟩
  rfl⟩

end GapModularTranslations.Proofs
