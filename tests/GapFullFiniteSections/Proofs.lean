import GapFullFiniteSections.Article

namespace GapFullFiniteSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x
  exact FullFiniteSectionEquiv.symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact FullFiniteProductEquiv.symm_apply_apply x⟩

end GapFullFiniteSections.Proofs
