import GapSortQC17.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC17.Proofs
open GapSortQC17 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X g; exact g.language_reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X g; exact ⟨g, rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f r L h; subst h; exact RegularExpression.matches'_map f r⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X R a h e; subst e; have : IsWellOrder X R := h; rw [dite_eq_left h, Ordinal.card_type]; exact Cardinal.mk_univ.symm⟩

end GapSortQC17.Proofs
