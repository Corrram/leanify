import GapFiniteExtensionFrobenius.Article

namespace GapFiniteExtensionFrobenius.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ _ x
  let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩
  let _ := x.1.property
  exact congrArg (fun y : FiniteField.Extension K x.1.1.val (x.2.1+1) => (⟨x.1,x.2.1,y⟩ : Leanify.Types.FiniteExtensionPoint K)) (FiniteField.Extension.frob_apply K x.1.1.val (x.2.1+1) (x := x.2.2))⟩

end GapFiniteExtensionFrobenius.Proofs
