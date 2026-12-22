import GapImageSquareIdentityLaws.Article

namespace GapImageSquareIdentityLaws.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨t⟩,f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,⟨t⟩,f,g,h,x,y⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,⟨t⟩,f⟩
  exact image.fac f.hom⟩

end GapImageSquareIdentityLaws.Proofs
