import GapUnblockJB898.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB898.Proofs
open GapUnblockJB898 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Matrix.ProjGenLinGroup.lift_mk z.scalars z.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Matrix.ProjGenLinGroup.lift_comp_mk z.scalars⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ : Fact (Even (Fintype.card (Fin (z.m + 1)))) := ⟨by simpa using z.h⟩
  exact Matrix.ProjGenLinGroup.val_signDet_mk z.g⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

end GapUnblockJB898.Proofs
