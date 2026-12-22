import GapAffineModuleStalks.Article

namespace GapAffineModuleStalks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, U⟩
  rfl⟩

end GapAffineModuleStalks.Proofs
