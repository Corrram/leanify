import GapCombinatorialWordPatterns.Article

namespace GapCombinatorialWordPatterns.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,I,f,h⟩
  intro a i hi
  change (f i).getD a = a
  rw [hi]
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,I,J,f,h⟩
  intro a i j hi
  change (f i).elim id a = a j
  rw [hi]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,I,K,l,c⟩
  rfl⟩

end GapCombinatorialWordPatterns.Proofs
