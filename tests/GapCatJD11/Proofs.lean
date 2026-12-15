import GapCatJD11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD11.Proofs
open GapCatJD11 Leanify.Types CategoryTheory

/- mapmon -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact h.1, by
  unfold claim0
  intro C _ _ D _ _ F ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.Faithful F := hf
  exact (inferInstanceAs (Functor.mapMon F).Faithful)⟩
/- mapgrp -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; rename_i h; exact h.1, by
  unfold claim1
  intro C _ _ D _ _ F ⟨h, hf⟩
  rw [dite_eq_left h]
  let _ := h.some
  have hF : Functor.Faithful F := hf
  exact (inferInstanceAs (Functor.mapGrp F).Faithful)⟩

end GapCatJD11.Proofs
