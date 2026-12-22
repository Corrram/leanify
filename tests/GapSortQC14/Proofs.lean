import GapSortQC14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC14.Proofs
open GapSortQC14 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X S M; exact M.toNFA_correct⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X S M w q L e h; subst e; subst h; exact (Language.leftQuotient_accepts_apply M w).symm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X S M w q h; have : w = [] := List.length_eq_zero_iff.1 (by exact_mod_cast h); subst this; rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro a b c _; exact mul_assoc a b c⟩

end GapSortQC14.Proofs
