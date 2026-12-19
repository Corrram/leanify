import GapSingleLetterTransitions.Article

namespace GapSingleLetterTransitions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,S,f,s,t⟩
  intro a
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,S,f,s,t⟩
  intro a
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,S,f,s,t⟩
  intro a
  rfl⟩

end GapSingleLetterTransitions.Proofs
