import GapOrdCatJC6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdCatJC6.Proofs
open GapOrdCatJC6 Leanify.Types

-- a4objFinBoolAlg
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro F M _ _ X rfl rfl; rfl⟩

-- a4objPointed
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X M x y ⟨rfl, h⟩; cases h; rfl⟩

end GapOrdCatJC6.Proofs
