import GapAddMagmaSubstitutions.Article

namespace GapAddMagmaSubstitutions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ x
  exact FreeAddMagma.toFreeAddSemigroup_map x.1 x.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ x
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M _ x
  rfl⟩

end GapAddMagmaSubstitutions.Proofs
