import GapCutsJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapCutsJC2.Proofs
open GapCutsJC2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X Y R A B x y ⟨⟨c, rfl, rfl⟩, hx, hy⟩; exact c.rel_extent_intent hx hy⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X Y R A B C ⟨⟨c, rfl, rfl⟩, h⟩ q hq; rw [← c.lowerPolar_intent]; intro y hy; exact hq (fun x hx => c.rel_extent_intent (h x hx) hy)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y R A B C ⟨⟨c, rfl, rfl⟩, h⟩ q hq; rw [← c.upperPolar_extent]; intro y hy; exact hq (fun x hx => c.rel_extent_intent hy (h x hx))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X Y R A C h p hp; exact (h p).2 (fun y hy => hy hp)⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X Y R S A B ⟨rfl, c, rfl, rfl⟩; exact ⟨c.swap, rfl, rfl⟩⟩

end GapCutsJC2.Proofs
