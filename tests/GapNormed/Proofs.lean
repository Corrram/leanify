import GapNormed.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNormed.Proofs
open GapNormed Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; infer_instance⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; infer_instance⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; infer_instance⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; infer_instance⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A B hAB hA; exact hA.superset hAB⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; infer_instance⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; infer_instance⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; infer_instance⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro V _ P _ _ p q v hv; subst hv; exact dist_eq_norm_vsub V p q⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; infer_instance⟩
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; infer_instance⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro E _ _ x y; exact InnerProductSpaceable.parallelogram_identity x y⟩
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; infer_instance⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; exact norm_add_le _ _⟩
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; intros; exact isClosed_closure⟩
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; intro G _ X _ _ _ x; exact MulAction.dense_orbit G x⟩
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; intros; exact isClosed_closure⟩
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; intros; exact isClosed_closure⟩
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intros; exact isClosed_closure⟩
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intros; exact isClosed_closure⟩
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; intros; exact isClosed_closure⟩
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; intros; exact isClosed_closure⟩
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; intros; exact isClosed_closure⟩
theorem proof23 : obligation23 := ⟨True.intro, by
  unfold claim23; intros; exact isClosed_closure⟩

end GapNormed.Proofs
