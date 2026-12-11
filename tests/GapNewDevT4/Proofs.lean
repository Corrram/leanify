import GapNewDevT4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapNewDevT4.Proofs
open GapNewDevT4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨e, rfl, rfl, rfl⟩ := h; exact e.bijOn⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨e, rfl, rfl, rfl⟩ := h; exact e.open_source⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i x hx h; obtain ⟨e, rfl, rfl, rfl⟩ := h; exact e.continuousOn x hx⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i x hx h; obtain ⟨e, rfl, rfl, rfl⟩ := h; exact e.continuousOn x hx⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i y hy h; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := h; exact e.right_inv hy⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i y hy h; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := h; exact e.map_target hy⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; rename_i y hy h; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := h; exact e.continuousOn_symm y hy⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; rename_i y hy h; obtain ⟨e, rfl, rfl, rfl, rfl⟩ := h; exact e.continuousOn_symm y hy⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; exact mem_chart_source _ _⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; rename_i φ hφ; rw [hφ]; exact mem_chart_target _ _⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; rename_i x φ hφ U hU V hV; exact ⟨chartAt _ x, (funext hφ).symm, (Set.ext hU).symm, (Set.ext hV).symm⟩⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rename_i x φ hφ U hU V hV; exact ⟨chartAt _ x, chart_mem_atlas _ x, (funext hφ).symm, (Set.ext hU).symm, (Set.ext hV).symm⟩⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rename_i x hx h; obtain ⟨⟨e, rfl, rfl, rfl, hI⟩, hC⟩ := h; exact (hI hx).2 hC⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; rename_i x hx h; obtain ⟨⟨e, rfl, rfl, rfl, hI⟩, hD⟩ := h; exact (hI hx).1 hD⟩

end GapNewDevT4.Proofs
