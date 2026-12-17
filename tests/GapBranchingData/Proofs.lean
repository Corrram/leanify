import GapBranchingData.Article

namespace GapBranchingData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro t n rfl
  exact congrArg (Sigma.mk t.1) (WType.ofSigma_toSigma t.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro n t rfl
  exact congrArg (Sigma.mk n.1) (WType.toSigma_ofSigma n.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro t v B ⟨rfl,h⟩
  exact h⟩

end GapBranchingData.Proofs
