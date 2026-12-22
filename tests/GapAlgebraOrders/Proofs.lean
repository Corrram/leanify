import GapAlgebraOrders.Article

namespace GapAlgebraOrders.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ c x y ⟨h,k⟩
  exact c.mul_mem h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro X _ c x y ⟨h,k⟩
  exact c.mul_mem h k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro X _ c x y ⟨h,k⟩
  exact c.add_mem h k⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro X _ _ _ x y z ⟨h,k⟩
  exact le_trans h k⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro X _ _ _ x y z ⟨h,k⟩
  exact le_trans h k⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro X _ x y z ⟨h,k⟩
  exact le_trans h k⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro x
  rfl⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro R _ s
  exact s.ne_zero⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro R _ X _ _ P B _
  exact B.2.symm⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro R _ X _ _ s
  exact s.2.2.2.snf⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro R _ d s _ a b h k
  let _ := s.1.ringA
  let _ := s.1.lieL
  let _ := s.1.modL
  let _ := s.1.action
  let _ := s.1.algA
  let _ := s.1.algL
  exact s.2.lie_mem' h k⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro R _ d e f _
  let _ := f.1.ringA
  let _ := f.1.lieL
  let _ := f.1.modL
  let _ := f.1.action
  let _ := f.1.algA
  let _ := f.1.algL
  let _ := f.2.1.ringA
  let _ := f.2.1.lieL
  let _ := f.2.1.modL
  let _ := f.2.1.action
  let _ := f.2.1.algA
  let _ := f.2.1.algL
  exact f.2.2.2.apply_lie⟩

end GapAlgebraOrders.Proofs
