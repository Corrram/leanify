import GapImagesOfHeterogeneousTranslationAssembly.Article

namespace GapImagesOfHeterogeneousTranslationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact D.h.eq_iff⟩

end GapImagesOfHeterogeneousTranslationAssembly.Proofs
