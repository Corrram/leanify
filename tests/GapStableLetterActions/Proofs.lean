import GapStableLetterActions.Article

namespace GapStableLetterActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d T _ x _
  exact congrArg (fun y => (⟨x.1,y⟩ : HnnNormal G)) ((HNNExtension.NormalWord.equiv x.1.1.iso x.1.2).apply_symm_apply x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d T _ x _
  exact congrArg (fun y => (⟨x.1,y⟩ : HnnNormal G)) ((HNNExtension.NormalWord.unitsSMulEquiv x.1.1.iso).symm_apply_apply x.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d T h
  subst d
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d T _ g
  rfl⟩

end GapStableLetterActions.Proofs
