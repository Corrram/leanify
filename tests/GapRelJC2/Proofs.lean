import GapRelJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapRelJC2.Proofs
open GapRelJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X A R h; have e : R = fun s t => s = t := by funext s t; exact propext (h s t)
  subst e; exact SetRel.image_id A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y f A R h; ext y; constructor
  · rintro ⟨x, hx, hr⟩; exact ⟨x, hx, (h x y).1 hr⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (h x _).2 rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X R h k; have := h; have := k; have : Nonempty X := ⟨(Classical.choose (h.exists_relSeries_with_length 0)) 0⟩; exact SetRel.not_finiteDimensional_iff.2 h k⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X U A B N h; exact h.1.anti h.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X U M N h; exact h.1.mono h.2⟩

end GapRelJC2.Proofs
