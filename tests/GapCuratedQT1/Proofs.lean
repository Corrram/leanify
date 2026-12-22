import GapCuratedQT1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT1.Proofs
open GapCuratedQT1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; exact BoundarylessManifold.isInteriorPoint⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; exact BoundarylessManifold.isInteriorPoint⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; exact BoundarylessManifold.isInteriorPoint⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; exact BoundarylessManifold.isInteriorPoint⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hφ _ hA; rw [hA, hφ]; exact ⟨_, mem_extChartAt_target _, rfl⟩⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h hx; exact IsOpen.uniqueMDiffWithinAt h hx⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact IsOpen.uniqueMDiffOn h⟩

end GapCuratedQT1.Proofs
