import GapDigraphJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapDigraphJC1.Proofs
open GapDigraphJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X D G x y ⟨rfl, h, hn⟩; exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hn, Or.inl h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X D G x y ⟨rfl, h⟩; exact h.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X D G H x y ⟨rfl, rfl, h⟩; exact D.toSimpleGraphStrict_subgraph_toSimpleGraphInclusive h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X D F rfl; exact fun _ _ _ => trivial⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X D x rfl; trivial⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X D x y rfl h; exact h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X D F h x y; exact fun hh => h hh⟩

end GapDigraphJC1.Proofs
