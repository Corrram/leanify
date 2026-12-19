import GapNestedQuotientFibers.Article

namespace GapNestedQuotientFibers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact NestedSetoidEquiv.symm_apply_apply x⟩

end GapNestedQuotientFibers.Proofs
