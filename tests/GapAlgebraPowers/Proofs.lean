import GapAlgebraPowers.Article

namespace GapAlgebraPowers.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ x
  exact inv_inv x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ x
  exact neg_neg x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ x
  exact inv_inv x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ x
  exact neg_neg x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ n _ ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X _ n _ ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro X _ n _ ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (inv_inv x)⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro x
  rfl⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro x
  rfl⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X _ d ⟨i,x⟩ _
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ X _ _ x
  exact neg_neg x⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  rintro R _ X _ _ ⟨i,x⟩
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  intro R _ _ _ X _ _ x
  exact (RayVector.equiv R X x).property⟩

end GapAlgebraPowers.Proofs
