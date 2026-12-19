import GapUnblockJB1845.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1845.Proofs
open GapUnblockJB1845 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact ⟨map_bot (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot), map_top (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot)⟩⟩

end GapUnblockJB1845.Proofs
