import GapTensorCharacterMaps.Article

namespace GapTensorCharacterMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro D
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro D
  let := D.1.r
  let := D.1.a
  let := D.1.b
  let := D.1.m
  let := D.1.n
  exact congrArg (Sigma.mk D.1) (CharacterModule.homEquiv.symm_apply_apply D.2)⟩

end GapTensorCharacterMaps.Proofs
