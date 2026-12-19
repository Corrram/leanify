import GapWideFactorizationMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWideFactorizationMaps.Proofs
open GapWideFactorizationMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact CategoryTheory.Limits.wideEqualizer.lift_ι A.k A.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.a
  let _ := A.b
  exact CategoryTheory.Limits.wideCoequalizer.π_desc A.k A.h⟩

end GapWideFactorizationMaps.Proofs
