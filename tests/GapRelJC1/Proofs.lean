import GapRelJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapRelJC1.Proofs
open GapRelJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y R A B D hD; constructor
  · rintro h y ⟨x, hx, hr⟩; exact (hD x).1 (h x hx) hr
  · intro h x hx; exact (hD x).2 fun y hr => h y ⟨x, hx, hr⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X Y R S B h; subst h; rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X Y R S h; subst h; rfl⟩

end GapRelJC1.Proofs
