import GapStructuredOrderMapValues.Article

namespace GapStructuredOrderMapValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,h,i,u,v,f,p,q⟩
  intro x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,h,i,f⟩
  intro p q x
  rfl⟩

end GapStructuredOrderMapValues.Proofs
