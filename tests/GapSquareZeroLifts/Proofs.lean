import GapSquareZeroLifts.Article

namespace GapSquareZeroLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, h, I, ⟨hi⟩, d, x⟩
  exact liftOfDerivationToSquareZero_mk_apply I hi d x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, h, I, ⟨hi⟩, d⟩
  exact (derivationToSquareZeroEquivLift I hi).symm_apply_apply d⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A, B, I, f, g, ⟨e⟩, x⟩
  exact diffToIdealOfQuotientCompEq_apply I f g e x⟩

end GapSquareZeroLifts.Proofs
