import GapShiftedPreimages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftedPreimages.Proofs
open GapShiftedPreimages Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.sh
  let _ := A.full
  exact CategoryTheory.Triangulated.AbelianSubcategory.shift_ι_map_ιK A.v A.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.sh
  let _ := A.full
  exact CategoryTheory.Triangulated.AbelianSubcategory.ι_map_πQ A.f A.g⟩

end GapShiftedPreimages.Proofs
