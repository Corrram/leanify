import GapLieSystems.Article

namespace GapLieSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ E
  let _ := E.lieK
  let _ := E.algK
  exact E.seq.proj_surjective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ L _ _ D x _ z rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro R _ L _ _ D x _ z rfl
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro R _ L _ _ u x rfl
  let e := LieAlgebra.LoopAlgebra.toFinsupp R ℤ L
  change e (e.symm (Finsupp.single 0 x)) 0 = x
  rw [e.apply_symm_apply, Finsupp.single_eq_same]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ w g rfl
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro G _ X _ f x y z ⟨rfl, rfl⟩
  rfl⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro G _ I P w hw
  exact P.lift_rel_eq_one hw⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro G _ X _ T
  exact T.is_generator⟩

end GapLieSystems.Proofs
