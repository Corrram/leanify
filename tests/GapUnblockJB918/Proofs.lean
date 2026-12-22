import GapUnblockJB918.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB918.Proofs
open GapUnblockJB918 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (TopCat.Sheaf.objSupIsoProdEqLocus_hom_fst z.F z.U z.V z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.Sheaf.objSupIsoProdEqLocus_hom_snd _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CategoryTheory.ConcreteCategory.congr_hom ((z.F.objSupIsoProdEqLocus z.U z.V).hom_inv_id) z.s⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact z.G.toLocalizationPresheaf.naturality _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact z.F.presheaf.toTotalQuotientPresheaf.naturality _⟩

end GapUnblockJB918.Proofs
