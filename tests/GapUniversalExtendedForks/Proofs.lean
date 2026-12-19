import GapUniversalExtendedForks.Article

namespace GapUniversalExtendedForks.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  simp only [CategoryTheory.Limits.IsLimit.lift_self]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CategoryTheory.Limits.IsColimit.desc_self]
  rfl⟩

end GapUniversalExtendedForks.Proofs
