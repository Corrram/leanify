import GapArithmeticPeriods.Article

namespace GapArithmeticPeriods.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro H h
  let : H.HasDetOne := h
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro H h
  let : H.IsArithmetic := h
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro H
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro H
  exact H.val.strictWidthInfty_nonneg⟩

end GapArithmeticPeriods.Proofs
