import GapBicategoryComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryComparisons.Proofs
open GapBicategoryComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i F A h X Y f
  subst A
  exact F.map₂_id f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A h X
  exact A.2.mapIdIso_inv ▸ Iso.isIso_inv (A.2.mapIdIso X)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A h X
  exact A.2.mapIdIso_hom ▸ Iso.isIso_hom (A.2.mapIdIso X)⟩

end GapBicategoryComparisons.Proofs
