import GapUnblockJB181.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB181.Proofs
open GapUnblockJB181 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact f.2.2.1.hom'.property.continuous.continuousAt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact fun h => f.2.2.1.hom.prop (i := ()) ⟨_, h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact f.2.2.1.hom'.continuous.continuousAt⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f
  exact f.2.2.1.normNoninc _⟩

end GapUnblockJB181.Proofs
