import GapPFunJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPFunJC2.Proofs
open GapPFunJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f B C hC x hx; exact (hC x).2 (PFun.preimage_subset_core f B hx)⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intro X Y _ f A D hD x hx y; exact (hD x).1 hx.2, by
  unfold claim1; intro X Y _ f A D hD x hx y hy C hC; have h := (hD x).1 hx.2; rw [dite_eq_left h] at hy; subst hy; exact (hC _).2 ⟨x, hx.1, Part.get_mem h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ Y _ f h; exact h.partrec⟩

end GapPFunJC2.Proofs
