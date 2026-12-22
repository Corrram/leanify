import GapCyclicClosureTransport.Article

namespace GapCyclicClosureTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g1
  let := D.1.o1
  let := D.1.m1
  let := D.1.g2
  let := D.1.o2
  let := D.1.m2
  exact congrArg (Sigma.mk D.1) ((LinearOrderedCommGroup.closure_equiv_closure D.1.x D.1.y D.1.h).symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.1.g1
  let := D.1.o1
  let := D.1.m1
  let := D.1.g2
  let := D.1.o2
  let := D.1.m2
  exact congrArg (Sigma.mk D.1) ((LinearOrderedAddCommGroup.closure_equiv_closure D.1.x D.1.y D.1.h).symm_apply_apply D.2)⟩

end GapCyclicClosureTransport.Proofs
