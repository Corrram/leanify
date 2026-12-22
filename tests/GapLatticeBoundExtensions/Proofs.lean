import GapLatticeBoundExtensions.Article

namespace GapLatticeBoundExtensions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, l, f⟩
  intro x
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end GapLatticeBoundExtensions.Proofs
