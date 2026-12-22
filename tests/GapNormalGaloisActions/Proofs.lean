import GapNormalGaloisActions.Article

namespace GapNormalGaloisActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ _ x
  let _ := x.1.property
  exact AlgEquiv.restrictNormal_commutes x.2.1 (IntermediateField.fixedField x.1.val.1) x.2.2⟩

end GapNormalGaloisActions.Proofs
