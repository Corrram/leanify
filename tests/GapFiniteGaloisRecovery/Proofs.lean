import GapFiniteGaloisRecovery.Article

namespace GapFiniteGaloisRecovery.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ _ _ x
  exact IsGalois.fixedField_fixingSubgroup x⟩

end GapFiniteGaloisRecovery.Proofs
