import GapSubstructurePresentations.Article

namespace GapSubstructurePresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L,M,s,u,h⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L,M,s,u,h⟩
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L,M,N,s,t,u,v,e⟩
  exact ⟨rfl,rfl⟩⟩

end GapSubstructurePresentations.Proofs
