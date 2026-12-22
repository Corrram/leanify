import GapAssemblingFiberPermutations.Article

namespace GapAssemblingFiberPermutations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  exact congrArg (Sigma.mk D.1) ((DomMulAct.stabilizerMulEquiv D.1.f).symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  exact congrArg (Sigma.mk D.1) ((DomMulAct.stabilizerMulEquiv D.1.f).apply_symm_apply D.2)⟩

end GapAssemblingFiberPermutations.Proofs
