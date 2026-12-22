import GapSortQC19.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC19.Proofs
open GapSortQC19 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro a b _; exact add_comm a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro a b c _; exact add_assoc a b c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X S M w A L e h; subst e; subst h; ext v; exact (NFA.append_mem_acceptsFrom M).symm⟩

end GapSortQC19.Proofs
