import GapHNNReduction.Article

namespace GapHNNReduction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d T _ x _
  simp only [HNNExtension.NormalWord.unitsSMul, dite_eq_left x.2.2.property]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d T _ x _
  exact congrArg (fun y => (⟨x.1.1,y⟩ : HnnElement G)) (HNNExtension.NormalWord.prod_cons x.1.1.iso x.2.1 x.2.2.1 x.2.2.2.val x.2.2.2.property.1 x.2.2.2.property.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d T _ x _
  exact congrArg Subtype.val (HNNExtension.NormalWord.unitsSMulGroup_snd x.1.1.iso x.1.2 x.2.2.1 x.2.2.2.val.head)⟩

end GapHNNReduction.Proofs
