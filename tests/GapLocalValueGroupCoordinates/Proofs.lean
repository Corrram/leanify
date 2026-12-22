import GapLocalValueGroupCoordinates.Article

namespace GapLocalValueGroupCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,v,t,⟨l⟩,x⟩
  exact (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm_apply_apply x⟩

end GapLocalValueGroupCoordinates.Proofs
