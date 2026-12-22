import GapClosureAndNucleusPresentations.Article

namespace GapClosureAndNucleusPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,f,u,p⟩
  intro x
  exact p x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,h,f,p,u⟩
  intro x
  let := h
  exact le_antisymm (p x) (u _)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,h,s⟩
  intro p q
  rfl⟩

end GapClosureAndNucleusPresentations.Proofs
