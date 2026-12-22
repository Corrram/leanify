import GapDiscreteArchimedeanCoordinates.Article

namespace GapDiscreteArchimedeanCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.1.g
  let := D.1.o
  let := D.1.m
  let := D.1.a
  exact congrArg (Sigma.mk D.1) ((LinearOrderedCommGroup.multiplicative_int_orderMonoidIso_of_isLeast_one_lt D.1.h).symm_apply_apply D.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.1.g
  let := D.1.o
  let := D.1.m
  let := D.1.a
  exact congrArg (Sigma.mk D.1) ((LinearOrderedAddCommGroup.int_orderAddMonoidIso_of_isLeast_pos D.1.h).symm_apply_apply D.2)⟩

end GapDiscreteArchimedeanCoordinates.Proofs
