import GapPairIntersectionRestriction.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPairIntersectionRestriction.Proofs
open GapPairIntersectionRestriction Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  change S.F.map (𝟙 _ ≫ _) = S.F.map (_ ≫ 𝟙 _)
  rw [Category.id_comp, Category.comp_id]⟩

end GapPairIntersectionRestriction.Proofs
