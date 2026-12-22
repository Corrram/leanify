import GapDualJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapDualJC1.Proofs
open GapDualJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X R hR S h s t; subst h; exact ⟨fun h => h.1, fun h => ⟨h, hR s t h⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X R h; exact ⟨fun x hx => (WellFounded.irrefl h).irrefl x hx⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y R A B hB C hC x hx; exact (hC x).2 fun y hy => (hB y).1 hy hx⟩

theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; intro X Y z s h t a b; exact h, by
  unfold claim3; intro X Y R s hs B a ha D hD; obtain ⟨F, rfl⟩ := hs; have e : D = (JCRel R).core B := Set.ext hD; subst e; rw [ha, ZFilOf_sets]; exact Iff.rfl⟩

end GapDualJC1.Proofs
