import GapLinearSequenceSplittings.Article

namespace GapLinearSequenceSplittings.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ s x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((Function.Exact.splitInjectiveEquiv d.ex d.sur).symm_apply_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ s x _
  let d := x.1
  exact congrArg (Sigma.mk d) ((Function.Exact.splitSurjectiveEquiv d.ex d.inj).symm_apply_apply x.2)⟩

end GapLinearSequenceSplittings.Proofs
