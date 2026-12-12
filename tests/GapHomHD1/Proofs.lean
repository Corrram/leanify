import GapHomHD1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomHD1.Proofs
open GapHomHD1 Leanify.Types

theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; casesm* _ ∧ _; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim0; intro C _ _ D _ _ _ _ F hF K L p _ q _ hz; have := hF.1; exact ⟨fun _ _ _ => (((HDBifOf C D F).map_isZero hz).obj _).eq_of_tgt _ _⟩⟩
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; casesm* _ ∧ _; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim1; intros; infer_instance⟩

theorem proof2 : obligation2 := ⟨by unfold meaningful2; intros; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim2; intros C _ _ _ _ _ _ K L p q _ _ hz; exact ⟨fun _ _ _ => ((CategoryTheory.Functor.map_isZero (CategoryTheory.MonoidalCategory.curriedTensor C) hz).obj _).eq_of_tgt _ _⟩⟩
theorem proof3 : obligation3 := ⟨by unfold meaningful3; intros; exact ⟨fun _ => inferInstance, fun _ _ => inferInstance⟩, by
  unfold claim3; intro C _ _ _ _ _ _ K L p _ ha; exact ha _⟩

theorem proof4 : obligation4 := ⟨by unfold meaningful4; intros; casesm* _ ∧ _; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim4; intro C _ _ D _ _ _ _ F hF K L p _ q _ hz; have := hF.1; exact ⟨fun _ _ _ => (((HDBifOf C D F).map_isZero hz).obj _).eq_of_tgt _ _⟩⟩
theorem proof5 : obligation5 := ⟨by unfold meaningful5; intros; casesm* _ ∧ _; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim5; intros; infer_instance⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; intros; repeat' (first | assumption | (exact fun _ => inferInstance) | (refine ⟨?_, ?_⟩) | (intro _)), by
  unfold claim6; intros C _ _ _ _ _ _ K L p q _ _ hz; exact ⟨fun _ _ _ => ((CategoryTheory.Functor.map_isZero (CategoryTheory.MonoidalCategory.curriedTensor C) hz).obj _).eq_of_tgt _ _⟩⟩
theorem proof7 : obligation7 := ⟨by unfold meaningful7; intros; exact ⟨fun _ => inferInstance, fun _ _ => inferInstance⟩, by
  unfold claim7; intro C _ _ _ _ _ _ K L p _ ha; exact ha _⟩

end GapHomHD1.Proofs
