import GapAntisymJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapAntisymJC2.Proofs
open GapAntisymJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ p x y ⟨rfl, rfl⟩; exact LTSeries.head_le_last p⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; assumption, by
  unfold claim1; rintro X _ Y _ p q f hf rfl; rw [dite_eq_left hf]; rfl⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intros; assumption, by
  unfold claim2; rintro X _ Y _ p q f hf x ⟨rfl, rfl⟩; rw [dite_eq_left hf]; exact LTSeries.head_map p f hf⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intros; assumption, by
  unfold claim3; rintro X _ hX _ p q rfl; rw [dite_eq_left hX]; exact_mod_cast LTSeries.longestOf_is_longest p⟩

end GapAntisymJC2.Proofs
