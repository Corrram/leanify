import GapAlgebraArrows.Article

namespace GapAlgebraArrows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D
  exact D.2.2.2.d_map⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x v i j h e
  exact (_root_.AlternatingMap.map_eq_zero_of_eq (R := R) (f := x.2.2.2) v h e)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ x
  exact x.2.2.toIsometry'.map_app⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ _ _ x
  exact x.2.2.hom.continuous⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro C _ _ M f rfl
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C _ x
  exact MonCat.FilteredColimits.M.mk_surjective x.1 x.2⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C _ x
  exact AddMonCat.FilteredColimits.M.mk_surjective x.1 x.2⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro ⟨A,B,f,x⟩
  exact congrArg (fun y => (⟨A,B,f,y⟩ : CosetInfinityPoint)) ((GrpCat.SurjectiveOfEpiAuxs.tau f).symm_apply_apply x)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro x
  exact map_top x.2.2.hom⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro X Y f x y rfl
  rfl⟩

end GapAlgebraArrows.Proofs
