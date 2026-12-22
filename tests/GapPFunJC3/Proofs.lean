import GapPFunJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapPFunJC3.Proofs
open GapPFunJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X Y Z f g h e p q hp hq; subst e hp hq; exact (PFun.coe_comp g f).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ O f; exact Iff.rfl⟩

end GapPFunJC3.Proofs
