import GapFiniteClassRules.Article

namespace GapFiniteClassRules.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.g
  let := D.o
  let := D.m
  let := D.p
  exact congrArg (Sigma.mk D) (FiniteMulArchimedeanClass.liftOrderHom_mk D.f D.h D.x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D
  let := D.g
  let := D.o
  let := D.m
  let := D.p
  exact congrArg (Sigma.mk D) (FiniteArchimedeanClass.liftOrderHom_mk D.f D.h D.x.2)⟩

end GapFiniteClassRules.Proofs
