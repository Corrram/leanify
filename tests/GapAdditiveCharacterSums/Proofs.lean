import GapAdditiveCharacterSums.Article

namespace GapAdditiveCharacterSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  let _ := Classical.decEq x.1
  refine congrArg (fun y => (⟨x.1,x.2.1,y⟩ : AdditiveCharacterSystem M)) ?_
  funext i
  apply AddChar.toAddMonoidHomEquiv.injective
  simp only [AddChar.directSum, Equiv.apply_symm_apply]
  ext a
  simp only [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  rfl⟩

end GapAdditiveCharacterSums.Proofs
