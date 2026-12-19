import GapAddPartialSubstitutions.Article

namespace GapAddPartialSubstitutions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X x
  rcases x with ⟨f,w⟩
  change Option.map FreeAddMagma.toFreeAddSemigroup (traverse f w) = traverse f (FreeAddMagma.toFreeAddSemigroup w)
  induction w using FreeAddMagma.recOnAdd with
  | ih1 x =>
    change Option.map FreeAddMagma.toFreeAddSemigroup (FreeAddMagma.of <$> f x) = (FreeAddSemigroup.of <$> f x)
    cases f x <;> rfl
  | ih2 a b ha hb =>
    rw [FreeAddMagma.traverse_add, map_add, FreeAddSemigroup.traverse_add, ← ha, ← hb]
    cases traverse f a <;> cases traverse f b <;> rfl⟩

end GapAddPartialSubstitutions.Proofs
