import GapMatroidJC4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapMatroidJC4.Proofs
open GapMatroidJC4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X M hM h; have := h; exact inferInstance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M hM h; have := h; exact M.not_rankFinite⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M hM h; have := h; exact inferInstance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X M hM; exact inferInstance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X A; exact rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X A B h N hN e; subst e; exact Matroid.freeOn_indep h⟩

end GapMatroidJC4.Proofs
