import GapCyclicUnitCharacters.Article

namespace GapCyclicUnitCharacters.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨M, R, m, f, d, r, ⟨h⟩, a⟩
  exact congrArg (fun y => (⟨M, R, m, f, d, r, ⟨h⟩, y⟩ : CyclicCharacterEntry)) ((MulChar.equiv_rootsOfUnity M R).symm_apply_apply a)⟩

end GapCyclicUnitCharacters.Proofs
