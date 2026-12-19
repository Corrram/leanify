import GapPresheafCharacteristicMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresheafCharacteristicMaps.Proofs
open GapPresheafCharacteristicMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact CategoryTheory.Presheaf.comp_χ_eq A.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A h
  exact CategoryTheory.Presheaf.isPullback_χ_truth A.2.2⟩

end GapPresheafCharacteristicMaps.Proofs
