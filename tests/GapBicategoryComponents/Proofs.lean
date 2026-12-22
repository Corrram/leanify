import GapBicategoryComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryComponents.Proofs
open GapBicategoryComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact A.2.2.adj.left_triangle⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact A.2.2.2.2.conjugateEquiv_τl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A f B h
  rcases h with ⟨rfl,rfl⟩
  rfl⟩

end GapBicategoryComponents.Proofs
