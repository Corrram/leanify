import GapCocardinalBounds.Article

namespace GapCocardinalBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, c, h, S⟩ e
  exact Filter.compl_mem_cocardinal_of_card_lt (s := S) (hreg := h.down) e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, c, h, S⟩ e
  exact (Filter.eventuallyEmptyOrUniv_iff (s := S) (l := Filter.cocardinal X h.down)).mpr (.inr e)⟩

end GapCocardinalBounds.Proofs
