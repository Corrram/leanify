import GapFiniteIndexAdjunctions.Article

namespace GapFiniteIndexAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,S,d,A,⟨j⟩,B,x⟩
  exact ((Rep.resIndAdjunction R S).homEquiv B A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,S,d,A,⟨j⟩,B,x⟩
  exact ((Rep.coindResAdjunction R S).homEquiv A B).symm_apply_apply x⟩

end GapFiniteIndexAdjunctions.Proofs
