import GapUnblockJB434.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB434.Proofs
open GapUnblockJB434 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.disj.map_injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact p.diam.map_continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  let := p.complete
  exact CantorScheme.ClosureAntitone.map_of_vanishingDiam p.diam p.nest p.ne⟩

end GapUnblockJB434.Proofs
