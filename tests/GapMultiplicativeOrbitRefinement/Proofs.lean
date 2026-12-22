import GapMultiplicativeOrbitRefinement.Article

namespace GapMultiplicativeOrbitRefinement.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g
  let := D.1.a
  exact congrArg (Sigma.mk D.1) ((MulAction.equivSubgroupOrbits D.1.X D.1.H).apply_symm_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.1.g
  let := D.1.a
  exact congrArg (Sigma.mk D.1) (congrArg (Sigma.mk D.2.1) ((MulAction.equivSubgroupOrbitsSetoidComap D.1.H D.2.1).symm_apply_apply D.2.2))⟩

end GapMultiplicativeOrbitRefinement.Proofs
