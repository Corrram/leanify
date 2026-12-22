import GapUnblockJB2103.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2103.Proofs
open GapUnblockJB2103 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  change z.h.hmul (z.p.hom 1,z.p.hom 1) = _; rw [z.p.hom₁]; exact z.h.hmul_e_e⟩

end GapUnblockJB2103.Proofs
