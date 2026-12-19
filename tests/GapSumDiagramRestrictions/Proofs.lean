import GapSumDiagramRestrictions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSumDiagramRestrictions.Proofs
open GapSumDiagramRestrictions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact (CategoryTheory.Sum.functorEquiv A.D A.E C).counitIso.hom_inv_id_app (A.F,A.G)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A X
  rfl⟩

end GapSumDiagramRestrictions.Proofs
