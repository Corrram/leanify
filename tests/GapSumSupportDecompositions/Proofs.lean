import GapSumSupportDecompositions.Article

namespace GapSumSupportDecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,M,s,f⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,M,s,f⟩
  intro a b
  exact ⟨rfl,rfl⟩⟩

end GapSumSupportDecompositions.Proofs
