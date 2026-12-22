import GapDisjointIndexFans.Article

namespace GapDisjointIndexFans.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,K,G,a,d,b,k⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,K,G,a,d,b,k⟩
  rfl⟩

end GapDisjointIndexFans.Proofs
