import GapSelectedHomologyProjections.Article

namespace GapSelectedHomologyProjections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S⟩
  exact S.leftHomologyData.wi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S⟩
  exact S.rightHomologyData.wp⟩

end GapSelectedHomologyProjections.Proofs
