import GapImageUniversalArrows.Article

namespace GapImageUniversalArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,f,F,s⟩
  exact (F.toMonoIsImage).fac_lift s⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact (Image.isImage f).fac_lift s⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,f,⟨h⟩,s⟩
  exact ((Image.imageFactorisation f).isImage).fac_lift s⟩

end GapImageUniversalArrows.Proofs
