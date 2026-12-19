import GapFiniteSetSumOperations.Article

namespace GapFiniteSetSumOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,f,g⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,g,h,i⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,s⟩
  exact Finset.toLeft_disjSum_toRight⟩

end GapFiniteSetSumOperations.Proofs
