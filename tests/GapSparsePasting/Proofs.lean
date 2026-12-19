import GapSparsePasting.Article

namespace GapSparsePasting.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  classical
  rintro ⟨I, P, f, g⟩
  exact congrArg (fun p => (⟨I, P, p⟩ : SparseSplitInput)) (Prod.ext (Finsupp.subtypeDomain_piecewise f g) (Finsupp.subtypeDomain_not_piecewise f g))⟩

end GapSparsePasting.Proofs
