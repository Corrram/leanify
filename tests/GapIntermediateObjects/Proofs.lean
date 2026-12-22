import GapIntermediateObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIntermediateObjects.Proofs
open GapIntermediateObjects Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A
  exact A.2.2.2.prop_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C inst fl A y f
  exact ⟨_,CategoryTheory.Functor.map_preimage (IsFiltered.SmallFilteredIntermediate.inclusion A.2.1) f⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C inst fl A y f
  exact ⟨_,CategoryTheory.Functor.map_preimage (IsCofiltered.SmallCofilteredIntermediate.inclusion A.2.1) f⟩⟩

end GapIntermediateObjects.Proofs
