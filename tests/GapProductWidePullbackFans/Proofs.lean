import GapProductWidePullbackFans.Article

namespace GapProductWidePullbackFans.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,B,a,g,h,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,F,B,a,g,h,k⟩
  exact IsLimit.lift_self _⟩

end GapProductWidePullbackFans.Proofs
