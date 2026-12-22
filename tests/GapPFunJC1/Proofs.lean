import GapPFunJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPFunJC1.Proofs
open GapPFunJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y f; exact PFun.dom_coe f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y f B C hC D hD; rw [Set.ext hC, Set.ext hD]; exact PFun.preimage_eq f B⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y f B D hD x hx; exact (hD x).2 (PFun.preimage_subset_dom f B hx)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f O h; exact h.recursiveIn⟩

end GapPFunJC1.Proofs
