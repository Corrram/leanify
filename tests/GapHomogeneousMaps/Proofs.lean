import GapHomogeneousMaps.Article

namespace GapHomogeneousMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ D I _
  let _ := Classical.typeDecidableEq I.1.1
  let _ := I.1.2.2
  exact fun r _ h => I.2.toIdeal.mul_mem_left r h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ D f _ g rfl
  exact map_zero f.2.toRingHom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ _ f
  exact ⟨f.toEquiv.left_inv,f.toEquiv.right_inv⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ _ f
  exact map_zero f.toLinearEquiv⟩

end GapHomogeneousMaps.Proofs
