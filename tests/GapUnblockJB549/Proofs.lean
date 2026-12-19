import GapUnblockJB549.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB549.Proofs
open GapUnblockJB549 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  let _ := p.ring
  let _ := p.alg
  let _ := p.grp
  let _ := p.base
  let _ := p.ext
  let _ := p.tower
  exact (Submodule.span R p.s).surjective_tensorToSpan p.A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  rfl⟩

end GapUnblockJB549.Proofs
