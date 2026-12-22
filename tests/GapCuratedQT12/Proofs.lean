import GapCuratedQT12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCuratedQT12.Proofs
open GapCuratedQT12 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i ha _ hb h; rw [ha, hb] at h; have h := QTStoneCechOf.equiv.symm.injective h; have h2 := congrArg (stoneCechExtend continuous_id) h; simpa using h2⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨e, rfl⟩ := h; exact e.toHomeomorph.continuous⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rfl⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; assumption⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h; obtain ⟨e, _, _, rfl, _⟩ := h; exact e.open_source⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i hA _ hB _ hx; rw [hA] at hx; rw [hB]; exact BoxIntegral.TaggedPrepartition.iUnion_subset _ hx⟩
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i hA _ hB h _; rw [hA, hB]; exact Set.ext_iff.1 h.iUnion_eq _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i h; exact h.1⟩
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact NNReal.coe_nonneg _⟩

end GapCuratedQT12.Proofs
