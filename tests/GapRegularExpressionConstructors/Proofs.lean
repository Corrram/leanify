import GapRegularExpressionConstructors.Article

namespace GapRegularExpressionConstructors.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X Y f r h
  cases h
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X Y f r h
  cases h
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X a b h
  cases h
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X r s h
  cases h
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X r s t h
  cases h
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X r s t h
  cases h
  rfl⟩

end GapRegularExpressionConstructors.Proofs
