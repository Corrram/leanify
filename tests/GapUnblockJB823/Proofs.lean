import GapUnblockJB823.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB823.Proofs
open GapUnblockJB823 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Subsingleton.elim _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Subsingleton.elim _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact Subsingleton.elim _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact Subsingleton.elim _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact z.h.map_functorObj _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  exact Subsingleton.elim _ _⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro z
  exact Subsingleton.elim _ _⟩

end GapUnblockJB823.Proofs
