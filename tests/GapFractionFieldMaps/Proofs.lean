import GapFractionFieldMaps.Article

namespace GapFractionFieldMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ _ f x
  let _ := f.2.property.1
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ _ f x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ _ f
  exact f.2.val.surjective⟩

end GapFractionFieldMaps.Proofs
