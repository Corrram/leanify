import GapIntervalPairData.Article

namespace GapIntervalPairData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ I x rfl y rfl
  exact I.fst_le_snd⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X x y p rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x y p rfl
  rfl⟩

end GapIntervalPairData.Proofs
