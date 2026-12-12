import GapHomHD3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHD3.Proofs
open GapHomHD3 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; assumption, by
  unfold claim0; intro C _ _ K n _ q _ h; exact ⟨inferInstance, inferInstance, CochainComplex.quasiIsoAt_ιTruncLE K _ _ (Int.floor_le_floor h)⟩⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intro C _ _ K n _ q _ h; exact ⟨inferInstance, inferInstance, CochainComplex.quasiIsoAt_πTruncGE K _ _ (Int.floor_le_floor h)⟩⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; assumption, by
  unfold claim2; intro n _ C _ _ K L f h; exact ⟨⟨HomologicalComplex.truncGEMap (CategoryTheory.inv f) _, by simp [← HomologicalComplex.truncGEMap_comp], by simp [← HomologicalComplex.truncGEMap_comp]⟩⟩⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; assumption, by
  unfold claim3; intro n _ C _ _ K L f h; exact ⟨⟨HomologicalComplex.truncLEMap (CategoryTheory.inv f) _, by simp [← HomologicalComplex.truncLEMap_comp], by simp [← HomologicalComplex.truncLEMap_comp]⟩⟩⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; trivial, by
  unfold claim4; intro C _ _ _ K L f h; exact h⟩
end GapHomHD3.Proofs
