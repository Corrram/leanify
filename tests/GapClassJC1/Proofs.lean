import GapClassJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapClassJC1.Proofs
open GapClassJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro y K L x hy hx h; subst h; exact Class.sUnion_apply.2 ⟨y, hy, hx⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro y K L x hy hx h; subst h; exact Class.sInter_apply.1 hx y hy⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro y K L x hx hy h; subst h; exact Class.powerset_apply.1 hx hy⟩

end GapClassJC1.Proofs
