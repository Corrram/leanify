import GapAmalgamFactorSplits.Article

namespace GapAmalgamFactorSplits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ d x _
  let _ := x.1.groups
  classical
  exact congrArg (fun y => (⟨x.1,x.2.1,y⟩ : MarkedAmalgamWord G)) ((Monoid.PushoutI.NormalWord.equivPair x.2.1).symm_apply_apply x.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ d x _ w _ h
  subst w
  let _ := x.1.groups
  exact congrArg (fun y => (⟨x.1,y⟩ : AmalgamElement G)) (Monoid.PushoutI.NormalWord.prod_cons x.2.2.val.1 x.2.2.val.2 x.2.2.property.1 x.2.2.property.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ d
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ d g h
  cases h⟩

end GapAmalgamFactorSplits.Proofs
