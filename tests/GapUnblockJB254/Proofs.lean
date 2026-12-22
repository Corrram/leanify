import GapUnblockJB254.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB254.Proofs
open GapUnblockJB254 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K h
  exact (RingHom.toMorphismProperty_respectsIso_iff (P := K.mem)).mp h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro K h R S A B _ _ _ _ _ _ _ f g ha hb
  exact h (S := S) f g ha.1 hb.1⟩

end GapUnblockJB254.Proofs
