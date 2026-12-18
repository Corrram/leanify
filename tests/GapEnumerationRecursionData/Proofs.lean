import GapEnumerationRecursionData.Article

namespace GapEnumerationRecursionData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro E h
  let := E.2
  rw [FinEnum.recEmptyOption_of_card_eq_zero _ _ _ _ _ h (inferInstance : FinEnum PEmpty)]
  norm_num⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro E h
  let := E.2
  unfold FinEnum.recOnEmptyOption
  rw [FinEnum.recEmptyOption_of_card_eq_zero _ _ _ _ _ h (inferInstance : FinEnum PEmpty)]
  norm_num⟩

end GapEnumerationRecursionData.Proofs
