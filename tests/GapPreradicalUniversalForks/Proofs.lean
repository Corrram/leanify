import GapPreradicalUniversalForks.Article

namespace GapPreradicalUniversalForks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,P⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,P⟩
  exact IsColimit.desc_self _⟩

end GapPreradicalUniversalForks.Proofs
