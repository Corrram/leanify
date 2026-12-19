import GapGraphRelationPresentations.Article

namespace GapGraphRelationPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,r⟩
  intro x y
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,s⟩
  intro e
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G⟩
  rfl⟩

end GapGraphRelationPresentations.Proofs
