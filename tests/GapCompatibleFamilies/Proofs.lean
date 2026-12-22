import GapCompatibleFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCompatibleFamilies.Proofs
open GapCompatibleFamilies Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i G A
  exact Iso.isIso_hom (PreGaloisCategory.AutGalois.π G.1 A G.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i D j hj x
  let _ := D.succ
  exact D.d.map_succ j hj x⟩

end GapCompatibleFamilies.Proofs
