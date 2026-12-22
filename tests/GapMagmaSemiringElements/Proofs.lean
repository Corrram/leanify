import GapMagmaSemiringElements.Article

namespace GapMagmaSemiringElements.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x _ h
  exact congrArg (Sigma.mk x.1) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X x _ h
  exact congrArg (Sigma.mk x.1) h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X x _ rfl
  exact congrArg (Sigma.mk X) (one_mul (1 : X))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X x _ rfl
  exact congrArg (Sigma.mk X) (one_mul (1 : X))⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro T
  exact congrArg (Sigma.mk T) Order.pred_bot⟩

end GapMagmaSemiringElements.Proofs
