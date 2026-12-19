import GapExtensionBaseChanges.Article

namespace GapExtensionBaseChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ P x _
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ P
  rfl⟩

end GapExtensionBaseChanges.Proofs
