import GapValueRatios.Article

namespace GapValueRatios.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro K _ x
  refine congrArg (fun y => (⟨x.1,x.2.1,y⟩ : NonzeroRatioGroup K)) ?_
  apply Subtype.ext
  simp [MonoidWithZeroHom.valueGroup.mk]⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K _ x
  exact Units.ne_zero _⟩

end GapValueRatios.Proofs
