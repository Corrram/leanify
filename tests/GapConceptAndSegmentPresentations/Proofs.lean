import GapConceptAndSegmentPresentations.Article

namespace GapConceptAndSegmentPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,r,u,v,⟨h,i⟩⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,r,s,e⟩
  intro p x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,r,s,e,b⟩
  intro p
  exact ⟨rfl,fun _ => rfl⟩⟩

end GapConceptAndSegmentPresentations.Proofs
