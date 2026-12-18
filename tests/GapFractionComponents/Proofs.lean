import GapFractionComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFractionComponents.Proofs
open GapFractionComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i W P h
  change P.1 = W at h
  subst W
  exact P.2.2.2.hs⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  rw [h]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i h
  rw [h]⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i W P h
  change P.1 = W at h
  subst W
  exact P.2.2.2.hs⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i h
  rw [h]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intros
  rename_i h
  rw [h]⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intros
  rename_i W P h
  change P.1 = W at h
  subst W
  exact P.2.2.2.hs⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intros
  rename_i h
  rw [h]⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intros
  rename_i h
  rw [h]⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intros
  rename_i h
  rw [h]⟩

end GapFractionComponents.Proofs
