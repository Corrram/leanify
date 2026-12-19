import GapHomBaseChanges.Article

namespace GapHomBaseChanges.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, h, M, α, ⟨j⟩, f, x⟩
  exact IsBaseChange.linearMapLeftRightHom_comp_apply j α f x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, h, M, α, ⟨j⟩, ⟨hf⟩, ⟨hn⟩, t⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, S, h, M, α, ⟨j⟩, x⟩
  exact (IsBaseChange.tensorEquiv j S).symm_apply_apply x⟩

end GapHomBaseChanges.Proofs
