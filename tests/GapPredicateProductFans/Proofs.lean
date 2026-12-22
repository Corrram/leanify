import GapPredicateProductFans.Article

namespace GapPredicateProductFans.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,P,⟨h⟩⟩
  classical
  exact IsLimit.lift_self _⟩

end GapPredicateProductFans.Proofs
