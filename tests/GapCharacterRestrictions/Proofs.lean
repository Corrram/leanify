import GapCharacterRestrictions.Article

namespace GapCharacterRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact UnitRestrictionEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  rfl⟩

end GapCharacterRestrictions.Proofs
