import GapWittSelections.Article

namespace GapWittSelections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, p, P, x, n⟩
  exact WittVector.coeff_select P x n⟩

end GapWittSelections.Proofs
