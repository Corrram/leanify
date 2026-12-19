import GapAddLocalizationUniversalTests.Article

namespace GapAddLocalizationUniversalTests.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M,m,S,N,n,f,⟨a⟩,⟨b⟩,⟨c⟩,d⟩
  exact a d⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨M,m,S,x,y⟩
  intro P h
  exact AddLocalization.recOnSubsingleton₂ (r := P) x y h⟩

end GapAddLocalizationUniversalTests.Proofs
