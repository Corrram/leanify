import GapSerrePresentations.Article

namespace GapSerrePresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ I _ _ A x _
  exact congrArg (Sigma.mk x.1) (neg_neg x.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ N _ f
  exact map_one f.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M _ N _ f
  exact map_zero f.2⟩

end GapSerrePresentations.Proofs
