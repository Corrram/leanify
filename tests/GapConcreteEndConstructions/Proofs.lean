import GapConcreteEndConstructions.Article

namespace GapConcreteEndConstructions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F,x,k⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨J,j,F⟩
  exact IsLimit.lift_self _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨J,j,F⟩
  exact IsColimit.desc_self _⟩

end GapConcreteEndConstructions.Proofs
