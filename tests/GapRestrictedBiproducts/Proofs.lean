import GapRestrictedBiproducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedBiproducts.Proofs
open GapRestrictedBiproducts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h A X hX
  subst X
  let _ := A.total
  let _ := A.part
  let Y := CategoryTheory.Limits.biproduct (Subtype.restrict A.p A.f)
  exact congrArg (fun f : Y ⟶ Y => (⟨Y, Y, f⟩ : Leanify.Types.ArrowsOf C)) (CategoryTheory.Limits.biproduct.fromSubtype_toSubtype A.f A.p)⟩

end GapRestrictedBiproducts.Proofs
