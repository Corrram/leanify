import GapDualProductMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDualProductMaps.Proofs
open GapDualProductMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h X Y
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Limits.opProdIsoCoprod X Y).inv.unop)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c z h X Y
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.Limits.biprod.opIso X Y).inv.unop)⟩

end GapDualProductMaps.Proofs
