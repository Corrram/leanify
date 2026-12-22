import GapImagesOfAddExtensionEquivalence.Article

namespace GapImagesOfAddExtensionEquivalence.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.n
  let _ := D.a
  let _ := D.b
  let _ := D.g
  exact congrFun D.l _⟩

end GapImagesOfAddExtensionEquivalence.Proofs
