import GapPresentedEquivalences.Article

namespace GapPresentedEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact congrArg (Sigma.mk x) (Module.Relations.Solution.IsPresentation.uniq_var x.hs x.ht x.g)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ x
  rfl⟩

end GapPresentedEquivalences.Proofs
