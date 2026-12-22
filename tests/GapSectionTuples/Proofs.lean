import GapSectionTuples.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSectionTuples.Proofs
open GapSectionTuples Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact CategoryTheory.Iso.hom_inv_id_apply (Equalizer.firstObjEqFamily A.1 A.2.2.1) A.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact funext h⟩

end GapSectionTuples.Proofs
