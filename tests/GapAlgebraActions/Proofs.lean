import GapAlgebraActions.Article

/-! # Coordinates, forms and algebra actions -/

namespace GapAlgebraActions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro K _ W p _ q _ s _ ⟨rfl, rfl⟩
  exact congrArg (Sigma.mk p.1) (WeierstrassCurve.Jacobian.Point.toAffineLift_neg p.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  classical
  rintro K _ W p _ q _ s _ ⟨rfl, rfl⟩
  exact congrArg (Sigma.mk p.1) (WeierstrassCurve.Projective.Point.toAffineLift_neg p.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro I u i rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro I u i rfl
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro I u i rfl
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro M _ u v x ⟨rfl, rfl⟩
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro R _ M _ _ r u hu v _ x ⟨rfl, rfl⟩
  change u.1 = r at hu
  subst r
  exact Module.AEval.of_symm_X_smul u.1 u.2⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro R _ M _ _ B C f a ⟨b, c, g, _, _, rfl⟩
  exact map_neg g.toLinearMap a⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro R _ M _ _ B C f ⟨b, c, g, _, _, rfl⟩
  exact g.toLinearEquiv.injective⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro R _ X Y ⟨e⟩
  exact ⟨e.symm⟩⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ A _ _ h
  exact neg_neg h⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  rintro R _ A _ _ B x y ⟨rfl, rfl⟩
  exact B.2.2.2.i_mul_j⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  rintro R _ A _ _ n a b x y ⟨rfl, rfl⟩
  exact map_mul n a b⟩

end GapAlgebraActions.Proofs
