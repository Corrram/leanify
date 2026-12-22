import GapImagesOfTranslationAssembly.Article

namespace GapImagesOfTranslationAssembly.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let _ := D.g
  let _ := D.h
  change D.e.symm (D.e D.y + D.b) = _
  rw [← D.k, Equiv.symm_apply_apply]⟩

end GapImagesOfTranslationAssembly.Proofs
