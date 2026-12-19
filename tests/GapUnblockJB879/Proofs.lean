import GapUnblockJB879.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB879.Proofs
open GapUnblockJB879 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact CategoryTheory.leOfHom ((z.h.adjunctionNhds z.x).unit.app z.U)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact CategoryTheory.leOfHom ((z.h.isOpenMap.adjunctionNhds z.x).counit.app z.W)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact CategoryTheory.leOfHom ((z.h.isInducing.adjunctionNhds z.x).unit.app z.W)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact CategoryTheory.leOfHom ((z.h.isInducing.adjunctionNhds z.x).counit.app z.U)⟩

end GapUnblockJB879.Proofs
