import GapUnblockJB914.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB914.Proofs
open GapUnblockJB914 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (z.X.str_incl z.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.X.join_distrib _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact Compactum.lim_eq_str z.u⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact Compactum.str_hom_commute _ _ _ _⟩

end GapUnblockJB914.Proofs
