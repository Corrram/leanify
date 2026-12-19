import GapModuleImageFactorizations.Article

namespace GapModuleImageFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,M,N,f,t⟩
  exact ModuleCat.image.lift_fac t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨b⟩,F⟩
  exact ((AddCommGrpCat.leftExactFunctorForgetEquivalence.unitIso (C := C)).app F).hom_inv_id⟩

end GapModuleImageFactorizations.Proofs
