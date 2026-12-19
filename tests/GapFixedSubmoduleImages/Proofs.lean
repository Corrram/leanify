import GapFixedSubmoduleImages.Article

namespace GapFixedSubmoduleImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) ((Submodule.giMapComap D.hf).choice_eq D.U D.h)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.r
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) ((Submodule.gciMapComap D.hf).choice_eq D.U D.h)⟩

end GapFixedSubmoduleImages.Proofs
