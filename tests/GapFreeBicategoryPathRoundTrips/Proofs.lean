import GapFreeBicategoryPathRoundTrips.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFreeBicategoryPathRoundTrips.Proofs
open GapFreeBicategoryPathRoundTrips Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let : Category (FreeBicategory.Hom S.X S.Y) := FreeBicategory.homCategory (B := C) S.X S.Y
  exact Discrete.eq_of_hom ((FreeBicategory.normalizeEquiv S.X S.Y).counit.app (.mk S.p))⟩

end GapFreeBicategoryPathRoundTrips.Proofs
