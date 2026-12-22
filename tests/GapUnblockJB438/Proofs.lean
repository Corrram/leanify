import GapUnblockJB438.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB438.Proofs
open GapUnblockJB438 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ p
  let := p.action
  exact isAddFoelner_maxAddFoelner G p.μ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ p
  let := p.s.action
  exact isAddFoelner_iff_tendsto p.l p.F⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ p
  let := p.s.action
  exact isAddFoelner_iff_tendsto p.l p.F⟩

end GapUnblockJB438.Proofs
