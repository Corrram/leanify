import GapFunctionFieldClassNumbers.Article

namespace GapFunctionFieldClassNumbers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨k, K, a, b, c, d, e, ⟨u⟩, ⟨v⟩, ⟨w⟩⟩ h
  exact (FunctionField.classNumber_eq_one_iff k K).mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨k, K, a, b, c, d, e, ⟨u⟩, ⟨v⟩, ⟨w⟩⟩ h
  exact (FunctionField.classNumber_eq_one_iff k K).mpr h⟩

end GapFunctionFieldClassNumbers.Proofs
