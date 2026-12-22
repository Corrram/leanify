import GapSortQC22.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC22.Proofs
open GapSortQC22 Leanify.Types

theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro T h; exact h.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro T c h; exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro L n; exact inferInstanceAs (IsEmpty Empty)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro M _ h; exact h.cg⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; assumption⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro M i N j h; cases i; cases j; obtain ⟨e, h⟩ := h; dsimp only [QCLang] at e; subst e; exact ⟨rfl, h.symm⟩⟩

theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; intros; exact ⟨rfl, rfl⟩, by
  unfold claim6; intro M _ N _ h; exact h.choose⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; exact inferInstanceAs (FirstOrder.Language.IsRelational FirstOrder.Language.empty)⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro L T h; subst h; rfl⟩

end GapSortQC22.Proofs
