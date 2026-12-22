import GapCommutingTranslations.Article

namespace GapCommutingTranslations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d
  exact (add_assoc d.1 d.2.2 d.2.1).symm⟩

end GapCommutingTranslations.Proofs
