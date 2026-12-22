import GapSliceProductProjections.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSliceProductProjections.Proofs
open GapSliceProductProjections Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.p
  let _ := S.b
  exact CategoryTheory.Over.prodLeftIsoPullback_hom_fst S.Y S.Z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.p
  let _ := S.b
  exact CategoryTheory.Over.prodLeftIsoPullback_hom_snd S.Y S.Z⟩

end GapSliceProductProjections.Proofs
