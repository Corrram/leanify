import GapModuleSheafFreePullbacks.Article

namespace GapModuleSheafFreePullbacks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,⟨h⟩,⟨a⟩⟩
  exact (SheafOfModules.freeFunctorCompPullbackIso f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,⟨h⟩,M⟩
  exact SheafOfModules.bijective_pushforwardSections f M⟩

end GapModuleSheafFreePullbacks.Proofs
