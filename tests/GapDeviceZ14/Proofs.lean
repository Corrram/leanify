import GapDeviceZ14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceZ14.Proofs
open GapDeviceZ14 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact Set.mem_image_of_mem Units.val (one_mem _)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact AntilipschitzWith.injective h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; assumption⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; subst_vars; exact (nnHolderNorm _ _).2⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; assumption⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; subst_vars; exact (NNReal.agm _ _).2⟩
end GapDeviceZ14.Proofs
