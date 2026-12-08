import GapSetsOfMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetsOfMaps.Proofs
open GapSetsOfMaps Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; exact h _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i h; exact Equicontinuous.equicontinuousOn h _⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact EquicontinuousAt.equicontinuousWithinAt h _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; exact UniformEquicontinuous.equicontinuous h⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i h; exact UniformEquicontinuous.uniformEquicontinuousOn h _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i h; obtain ⟨hsub, hs⟩ := h; intro x y hxy; obtain ⟨f, hf, hne⟩ := hs hxy; exact ⟨f, hsub f hf, hne⟩⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i hB f x hfx; exact (hB _).2 ⟨f, hfx.1, x, hfx.2, rfl⟩⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact UniformEquicontinuous.equicontinuous h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

end GapSetsOfMaps.Proofs
