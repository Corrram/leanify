import GapRelatedPairEvaluation.Article

namespace GapRelatedPairEvaluation.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,r,⟨h⟩,f,t⟩
  intro a b u
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,f,h⟩
  intro a b
  rfl⟩

end GapRelatedPairEvaluation.Proofs
