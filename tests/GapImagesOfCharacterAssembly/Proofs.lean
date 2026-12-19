import GapImagesOfCharacterAssembly.Article

namespace GapImagesOfCharacterAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.a
  let _ := D.b
  rw [pow_two]
  exact D.k _ _⟩

end GapImagesOfCharacterAssembly.Proofs
