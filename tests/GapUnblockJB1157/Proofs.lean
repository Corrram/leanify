import GapUnblockJB1157.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1157.Proofs
open GapUnblockJB1157 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact TopCat.pullbackIsoProdSubtype_inv_fst_apply z.f z.g z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact TopCat.pullbackIsoProdSubtype_inv_snd_apply z.f z.g z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact CategoryTheory.ConcreteCategory.congr_hom (TopCat.pullbackIsoProdSubtype z.f z.g).inv_hom_id z.x⟩

end GapUnblockJB1157.Proofs
