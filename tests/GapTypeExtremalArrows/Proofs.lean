import GapTypeExtremalArrows.Article

namespace GapTypeExtremalArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,f⟩
  exact Types.isTerminalPUnit.hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,f⟩
  exact Types.isInitialPEmpty.hom_ext _ _⟩

end GapTypeExtremalArrows.Proofs
