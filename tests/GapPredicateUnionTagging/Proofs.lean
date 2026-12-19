import GapPredicateUnionTagging.Article

namespace GapPredicateUnionTagging.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,p,q,h⟩
  intro x hx
  exact subtypeOrLeftEmbedding_apply_left x hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,p,q,h,⟨d⟩⟩
  intro x
  rfl⟩

end GapPredicateUnionTagging.Proofs
