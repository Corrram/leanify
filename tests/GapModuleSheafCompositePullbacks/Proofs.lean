import GapModuleSheafCompositePullbacks.Article

namespace GapModuleSheafCompositePullbacks.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,S,F,⟨u⟩,T,G,⟨v⟩,f,g,⟨a⟩,⟨b⟩,⟨k⟩⟩
  exact (SheafOfModules.pullbackComp.{0} f g).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,R,S,F,⟨u⟩,f,X,h,k⟩
  exact (SheafOfModules.pushforwardCompForgetToSheafModuleCat.{0,0,0,0,0,0} f X h k).hom_inv_id⟩

end GapModuleSheafCompositePullbacks.Proofs
