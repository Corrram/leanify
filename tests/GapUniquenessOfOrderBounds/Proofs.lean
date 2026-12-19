import GapUniquenessOfOrderBounds.Article

namespace GapUniquenessOfOrderBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,h,i⟩
  intro a b u l
  let := h
  let := i
  change a = ⊥ ∧ b = ⊤
  exact ⟨le_antisymm (l _) bot_le, le_antisymm le_top (u _)⟩⟩

end GapUniquenessOfOrderBounds.Proofs
