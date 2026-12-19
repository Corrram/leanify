import GapUnblockJB404.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB404.Proofs
open GapUnblockJB404 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ p
  exact inferInstanceAs (HomotopicalAlgebra.WeakEquivalence (HomotopicalAlgebra.CofibrantObject.HoCat.ιCompResolutionNatTrans.app p))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ p
  exact HomotopicalAlgebra.CofibrantObject.weakEquivalence_toHoCat_map_iff p.hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ p
  exact (HomotopicalAlgebra.CofibrantObject.weakEquivalence_toHoCat_map_iff _).trans ((HomotopicalAlgebra.CofibrantObject.weakEquivalence_homMk_iff _).trans ((HomotopicalAlgebra.CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff p.hom.hom).trans (by simp only [HomotopicalAlgebra.weakEquivalence_iff]; rfl)))⟩

end GapUnblockJB404.Proofs
