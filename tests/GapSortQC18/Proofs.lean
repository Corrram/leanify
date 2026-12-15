import GapSortQC18.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC18.Proofs
open GapSortQC18 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro X _ R a b h; exact ⟨h, fun e hl => by subst e; rw [dite_eq_left h] at hl; exact ⟨⟨h, hl⟩, h, hl⟩⟩, by
  unfold claim0; intros; rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X S M w A h e; have : w = [] := List.length_eq_zero_iff.1 (by exact_mod_cast h); subst this; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X S M w A h e; have : w = [] := List.length_eq_zero_iff.1 (by exact_mod_cast h)
  subst this; subst e
  refine Set.Subset.antisymm (fun s hs => ?_) (εNFA.subset_εClosure M _)
  induction hs with
  | base s h => exact h
  | step s t ht _ ih => exact εNFA.mem_εClosure_of_mem_step _ ht ih⟩

end GapSortQC18.Proofs
