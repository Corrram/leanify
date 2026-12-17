import GapAlgebraActionsOrder.Article

namespace GapAlgebraActionsOrder.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ X t y
  let _ : MulAction M X := t
  exact one_smul M y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ X t y
  let _ : AddAction M X := t
  exact zero_vadd M y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ X _ t y
  let _ : DistribMulAction M X := t
  exact one_smul M y⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro M _ X _ C ⟨c,x⟩ _ y _ a b rfl
  exact congrArg (Sigma.mk c) (add_vadd a b x).symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ S ⟨s,u⟩ rfl A e x h
  exact (u.isRelUpperSet' ((e x).mp h)).1⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X _ S ⟨s,u⟩ rfl A e x h
  exact (u.isRelLowerSet' ((e x).mp h)).1⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ _ s a h
  exact s.star_mem' h⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro X t u x y ⟨rfl,rfl⟩
  exact mul_smul t.2 t.2 x⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro X t u x y ⟨rfl,rfl⟩
  exact add_vadd t.2 t.2 x⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro K _ _ _ x y rfl
  exact map_neg ArchimedeanClass.FiniteResidueField.mk x⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ X _ _ P
  exact P.2.projective_quotient⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  rintro K _ ⟨i,x⟩
  exact congrArg (Sigma.mk i) (neg_neg x)⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  rintro ⟨p,x⟩
  let _ : Fact p.val.Prime := ⟨p.property⟩
  exact congrArg (Sigma.mk p) (neg_neg x)⟩

end GapAlgebraActionsOrder.Proofs
