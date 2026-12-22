import GapBinaryClassRules.Article

namespace GapBinaryClassRules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.g
  let := D.o
  let := D.m
  exact congrArg (Sigma.mk D) (MulArchimedeanClass.lift₂_mk D.f D.h D.x D.y)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.g
  let := D.o
  let := D.m
  exact congrArg (Sigma.mk D) (ArchimedeanClass.lift₂_mk D.f D.h D.x D.y)⟩

end GapBinaryClassRules.Proofs
