import GapSublatticeSections.Article

namespace GapSublatticeSections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, X, t, S, L, x⟩ h
  exact h⟩

end GapSublatticeSections.Proofs
