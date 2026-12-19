import GapLabelledLoopPaths.Article

namespace GapLabelledLoopPaths.Proofs
open Leanify.Types Quiver

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,x⟩
  exact SingleObj.toHom.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,w⟩
  exact SingleObj.pathToList_listToPath w⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,p⟩
  exact SingleObj.pathEquivList.symm_apply_apply p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,B,f⟩
  exact SingleObj.toPrefunctor.symm_apply_apply f⟩

end GapLabelledLoopPaths.Proofs
