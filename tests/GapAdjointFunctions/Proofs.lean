import GapAdjointFunctions.Article

namespace GapAdjointFunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ L _ _ f
  exact f.toEquiv.symm.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ M _ _ f
  exact f.2.2.toLinearEquiv.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A _ r u _ x h
  have hh := congrArg (fun z : RingQuot u.1 => z.toQuot) h
  rw [RingQuot.mkRingHom_def] at hh
  exact hh⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro f
  exact neg_neg f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ s h
  change s.order = 0 at h
  simp [h]⟩

end GapAdjointFunctions.Proofs
