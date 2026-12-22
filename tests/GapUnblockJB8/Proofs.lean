import GapUnblockJB8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB8.Proofs
open GapUnblockJB8 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro Z _ X _ Y _ i W _ j f g z hz w hw hg; subst hz hw hg; simp [JBInfinityOf]⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ i x y a ha b hb U hU h; subst ha hb
  exact ((SeparationQuotient.mk_eq_mk.1 (i.equiv.symm.injective h)).mem_open_iff hU.1).1 hU.2⟩

end GapUnblockJB8.Proofs
