import GapCohomologyRestrictions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCohomologyRestrictions.Proofs
open GapCohomologyRestrictions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact fun x y => map_add ((Sheaf.cohomologyPresheaf.{1} S.M S.n).map S.f.op).hom x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.a
  let := S.b
  exact map_zero ((Sheaf.cohomologyPresheaf.{1} S.M S.n).map S.f.op).hom⟩

end GapCohomologyRestrictions.Proofs
