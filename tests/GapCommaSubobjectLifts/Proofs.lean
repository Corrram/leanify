import GapCommaSubobjectLifts.Article

namespace GapCommaSubobjectLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,P⟩
  exact StructuredArrow.lift_projectSubobject P _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,P⟩
  exact CostructuredArrow.lift_projectQuotient P _⟩

end GapCommaSubobjectLifts.Proofs
