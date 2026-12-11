import GapTheories1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTheories1.Proofs
open GapTheories1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; intro hi; exact Set.disjoint_left.mp ModelWithCorners.disjoint_interior_boundary hi h⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i x h; exact (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intros; rename_i x h; exact h x⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; exact h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i hx h; exact h _ hx⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intros; rename_i x p h; have hp : p = fun _ => x := funext h; subst hp; exact Diffeology.isPlot_const⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intros; exact add_comm _ _⟩
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intros; exact mul_comm _ _⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intros; rename_i h; exact SimpleGraph.Connected.preconnected h⟩
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; intros; assumption⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; intros; assumption⟩
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intros; rfl⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intros; rfl⟩
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; intros; split_ifs <;> simp⟩

end GapTheories1.Proofs
