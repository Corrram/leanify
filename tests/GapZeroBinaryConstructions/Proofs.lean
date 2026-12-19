import GapZeroBinaryConstructions.Article

namespace GapZeroBinaryConstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,z,⟨h⟩,X⟩
  exact IsLimit.lift_self _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,z,⟨h⟩,X⟩
  exact IsLimit.lift_self _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,z,⟨h⟩,X⟩
  exact IsColimit.desc_self _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,z,⟨h⟩,X⟩
  exact IsColimit.desc_self _⟩

end GapZeroBinaryConstructions.Proofs
