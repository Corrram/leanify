import GapCatJD14.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD14.Proofs
open GapCatJD14 Leanify.Types CategoryTheory

/- mapcommmon -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact h.1, by
  unfold claim0
  intro C _ _ _ D _ _ _ F ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.Faithful F := hf
  exact (inferInstanceAs (Functor.mapCommMon F).Faithful)⟩
/- mapcommgrp -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact h.1, by
  unfold claim1
  intro C _ _ _ D _ _ _ F ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.Faithful F := hf
  exact (inferInstanceAs (Functor.mapCommGrp F).Faithful)⟩

end GapCatJD14.Proofs
