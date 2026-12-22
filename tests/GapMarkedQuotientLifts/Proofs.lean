import GapMarkedQuotientLifts.Article

namespace GapMarkedQuotientLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x
  exact RingQuot.lift_mkRingHom_apply x.2.1.val.toRingHom x.2.1.property x.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x
  rw [RingQuot.lift_def]
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ A _ _ x
  exact RingQuot.liftAlgHom_mkAlgHom_apply R x.2.1.val x.2.1.property x.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ A _ _ x
  rw [RingQuot.liftAlgHom_def]
  rfl⟩

end GapMarkedQuotientLifts.Proofs
