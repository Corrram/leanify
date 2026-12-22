import GapUnblockJB1844.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1844.Proofs
open GapUnblockJB1844 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact map_sup (SupHom.mk z.f z.sup) _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact map_inf (InfHom.mk z.f z.inf) _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact (OrderHom.ofClass (BoundedLatticeHom.mk (LatticeHom.mk (SupHom.mk z.f z.sup) z.inf) z.top z.bot)).monotone⟩

end GapUnblockJB1844.Proofs
