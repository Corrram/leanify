import GapHyperJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapHyperJC2.Proofs
open GapHyperJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X H A rfl; exact Hypergraph.IsComplete.completeOn A⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X H A B ⟨h, rfl⟩; exact Hypergraph.mem_completeOn.2 h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X H A ⟨rfl, h⟩; exact Hypergraph.IsTrivial.trivialOn h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X Y H K f x y ⟨rfl, e, he, hx, hy⟩; exact ⟨f '' e, Hypergraph.image_mem_edgeSet_image he, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y H K f A ⟨rfl, h⟩; exact Hypergraph.image_mem_edgeSet_image h⟩

end GapHyperJC2.Proofs
