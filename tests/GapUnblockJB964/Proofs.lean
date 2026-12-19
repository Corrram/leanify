import GapUnblockJB964.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB964.Proofs
open GapUnblockJB964 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact (TopCat.limitConeIsLimit z.F).fac _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact (TopCat.isLimitConeOfForget (F := z.F) z.l z.hl).fac _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  exact (TopCat.isColimitCoconeOfForget (F := z.F) z.d z.hd).fac _ _⟩

end GapUnblockJB964.Proofs
