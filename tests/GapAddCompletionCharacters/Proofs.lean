import GapAddCompletionCharacters.Article

namespace GapAddCompletionCharacters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ Y _ f
  exact Algebra.GrothendieckAddGroup.lift.symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ f x
  exact DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) x⟩

end GapAddCompletionCharacters.Proofs
