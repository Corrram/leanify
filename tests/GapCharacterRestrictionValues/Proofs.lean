import GapCharacterRestrictionValues.Article

namespace GapCharacterRestrictionValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,h,i,f⟩
  intro u
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,S,h,i,⟨j⟩,f⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,S,h,i,T,f⟩
  rfl⟩

end GapCharacterRestrictionValues.Proofs
