import GapCokleisliRoundTripMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCokleisliRoundTripMaps.Proofs
open GapCokleisliRoundTripMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact (CategoryTheory.Category.comp_id _).symm.trans (((CategoryTheory.Cokleisli.Adjunction.toCokleisliCompFromCokleisliIsoSelf S.T).hom.naturality S.f).trans (CategoryTheory.Category.id_comp _))⟩

end GapCokleisliRoundTripMaps.Proofs
