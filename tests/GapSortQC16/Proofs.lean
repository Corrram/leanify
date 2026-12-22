import GapSortQC16.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC16.Proofs
open GapSortQC16 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X S M w q h; have : w = [] := List.length_eq_zero_iff.1 (by exact_mod_cast h); subst this; rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X S M A a h; have h : A = ∅ := by rw [h]; exact Set.eq_empty_of_forall_notMem fun _ k => k trivial
  subst h; exact NFA.stepSet_empty M a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X S M A a h; have h : A = ∅ := by rw [h]; exact Set.eq_empty_of_forall_notMem fun _ k => k trivial
  subst h; exact εNFA.stepSet_empty a⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f a b c h; exact h.1 h.2.1 h.2.2⟩

end GapSortQC16.Proofs
