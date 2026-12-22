import GapPrintedExpressions.Article

namespace GapPrintedExpressions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro t p q rfl
  exact ⟨PrintedProductExpression p,PrintedProductExpression q,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro t p q rfl
  exact ⟨PrintedSumExpression p,PrintedSumExpression q,rfl⟩⟩

end GapPrintedExpressions.Proofs
