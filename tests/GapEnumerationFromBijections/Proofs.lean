import GapEnumerationFromBijections.Article

namespace GapEnumerationFromBijections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,e⟩
  intro n
  rfl⟩

end GapEnumerationFromBijections.Proofs
