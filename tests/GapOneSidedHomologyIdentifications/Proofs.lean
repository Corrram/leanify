import GapOneSidedHomologyIdentifications.Article

namespace GapOneSidedHomologyIdentifications.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,S,⟨h⟩⟩
  exact (ShortComplex.LeftHomologyData.ofHasKernel S h).isIso_π h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,S,⟨h⟩⟩
  exact (ShortComplex.RightHomologyData.ofHasCokernel S h).isIso_ι h⟩

end GapOneSidedHomologyIdentifications.Proofs
