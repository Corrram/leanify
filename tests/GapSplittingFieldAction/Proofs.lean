import GapSplittingFieldAction.Article

namespace GapSplittingFieldAction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ x
  let := x.split; exact Polynomial.Gal.galActionHom_restrict x.p E x.aut x.root⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ x
  rfl⟩

end GapSplittingFieldAction.Proofs
