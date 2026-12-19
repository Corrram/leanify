import GapFiniteExhaustionProducts.Article

namespace GapFiniteExhaustionProducts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨s,t,F,G⟩
  exact fun n => rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨s,⟨x,h⟩⟩
  simp [Set.subtypeInsertEquivOption]⟩

end GapFiniteExhaustionProducts.Proofs
