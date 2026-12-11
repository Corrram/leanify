import GapCatU9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatU9.Proofs
open GapCatU9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro J _ C _ _ F; exact ⟨CategoryTheory.Limits.limit.cone F, rfl, ⟨CategoryTheory.Limits.limit.isLimit F⟩⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro J _ C _ _ F; exact ⟨CategoryTheory.Limits.colimit.cocone F, rfl, ⟨CategoryTheory.Limits.colimit.isColimit F⟩⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩

end GapCatU9.Proofs
