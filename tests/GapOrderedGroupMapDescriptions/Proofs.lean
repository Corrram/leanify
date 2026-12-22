import GapOrderedGroupMapDescriptions.Article

namespace GapOrderedGroupMapDescriptions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) (OrderMonoidHom.copy_eq (OrderMonoidHom.mk' D.e (fun _ _ h => D.h.mpr h) D.law) D.f D.hf)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro D
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro D
  let := D.m
  let := D.n
  let := D.a
  let := D.b
  exact congrArg (Sigma.mk D) (OrderAddMonoidHom.copy_eq (OrderAddMonoidHom.mk' D.e (fun _ _ h => D.h.mpr h) D.law) D.f D.hf)⟩

end GapOrderedGroupMapDescriptions.Proofs
