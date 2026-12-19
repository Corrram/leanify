import GapUnblockJB402.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB402.Proofs
open GapUnblockJB402 Leanify.Types

open CategoryTheory
attribute [local instance] JBModelLocalizationOf.cat

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ _ X
  exact (HomotopicalAlgebra.CofibrantObject.HoCat.exists_resolution X).choose_spec.choose_spec.choose_spec.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ _ p
  exact HomotopicalAlgebra.CofibrantObject.HoCat.weakEquivalence_resolutionMap_iff p.hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ _ p
  let := p.loc
  exact inferInstanceAs ((HomotopicalAlgebra.CofibrantObject.ι ⋙ p.L).IsLocalization (HomotopicalAlgebra.weakEquivalences _))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ _ p
  let := p.loc
  infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro C _ _ p
  let := p.loc
  exact ⟨HomotopicalAlgebra.CofibrantObject.HoCat.toHoCatCompToLocalizationIso p.L⟩⟩

end GapUnblockJB402.Proofs
