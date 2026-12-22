import GapAddGroupExtensionSections.Article

namespace GapAddGroupExtensionSections.Proofs
open Leanify.Types
open Function

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨N,n,E,e,G,g,S,x⟩
  exact S.surjInvRightHom.rightInverse_rightHom x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨N,n,E,e,G,g,D,d,S,T,f,x⟩
  exact f.toAddEquiv.symm_apply_apply x⟩

end GapAddGroupExtensionSections.Proofs
