import GapCategoryCarriers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryCarriers.Proofs
open GapCategoryCarriers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i X x h
  change x.1 = X at h
  subst X
  exact ⟨x.2⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A x h
  change x.1 = A at h
  subst A
  exact ⟨x.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro M inst A
  let _ := A.2.1
  apply one_smul⟩

end GapCategoryCarriers.Proofs
