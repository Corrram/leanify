import GapCurriedFunctionData.Article

namespace GapCurriedFunctionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro s f rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro f A rfl
  rfl⟩

end GapCurriedFunctionData.Proofs
