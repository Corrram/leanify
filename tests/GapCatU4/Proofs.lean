import GapCatU4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU4.Proofs
open GapCatU4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact CategoryTheory.NatTrans.comp_app _ _ _⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; subst h; exact CategoryTheory.NatTrans.id_app _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact CategoryTheory.NatTrans.naturality _ _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; infer_instance⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro C _ D _ F G α _; exact ⟨CategoryTheory.asIso α⟩⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; infer_instance⟩
end GapCatU4.Proofs
