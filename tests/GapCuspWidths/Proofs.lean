import GapCuspWidths.Article

namespace GapCuspWidths.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro H
  exact H.val.widthInfty_nonneg⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro H h
  let _ := H.property
  exact H.val.isRegularAtInfty_iff.mp h⟩

end GapCuspWidths.Proofs
