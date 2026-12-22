import GapUnblockJB1059.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1059.Proofs
open GapUnblockJB1059 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hC
  let _ := z.hf
  exact AlgebraicGeometry.SheafedSpace.IsOpenImmersion.isoRestrict_hom_ofRestrict z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  rfl⟩

end GapUnblockJB1059.Proofs
