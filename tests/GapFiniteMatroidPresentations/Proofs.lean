import GapFiniteMatroidPresentations.Article

namespace GapFiniteMatroidPresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,E,P,r,z,s,h,t⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,d,E,P,z,s,h,t⟩
  rfl⟩

end GapFiniteMatroidPresentations.Proofs
