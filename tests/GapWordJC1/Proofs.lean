import GapWordJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapWordJC1.Proofs
open GapWordJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X v w h; exact FreeGroup.Red.Step.to_red h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X v w h; exact FreeGroup.Red.exact.2 ⟨w, h, FreeGroup.Red.refl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X v w h; subst h; classical exact FreeGroup.reduce.red⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X w; classical exact FreeGroup.isReduced_iff_reduce_eq.2 FreeGroup.reduce.idem⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X w u hu; subst hu; exact FreeGroup.inv_mk⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X c; exact Cycle.reverse_reverse c⟩

end GapWordJC1.Proofs
