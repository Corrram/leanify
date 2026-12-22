import GapPresentedGeneratorClasses.Article

namespace GapPresentedGeneratorClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X D
  rfl⟩

end GapPresentedGeneratorClasses.Proofs
