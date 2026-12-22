import GapDividedProjections.Article

namespace GapDividedProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X _ I J rfl x h
  exact J.2.isSubideal h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ Y _ I J f _
  exact f.2.2.toRingHom.map_one⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ _ _ Y _ _ _ f
  exact f.toMulEquiv.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X _ _ _ Y _ _ _ f
  exact f.toAddEquiv.bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X _ _ _ Y _ _ _ f
  exact f.toRingEquiv.bijective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ X _ _ f
  exact f.toCoalgEquiv.toLinearEquiv.bijective⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro X _ Y _ a b f _
  exact f.2.2.toEquiv.bijective⟩

end GapDividedProjections.Proofs
