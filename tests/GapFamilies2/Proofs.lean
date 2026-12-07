import GapFamilies2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFamilies2.Proofs
open GapFamilies2 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; assumption⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro I R _ A _ _ x h; exact h.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro I R _ e i h; exact h.idem i⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro I _ R _ e h; let _ := Fintype.ofFinite I; exact h.toOrthogonalIdempotents⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro I E _ _ p i j h; exact h.1.injective h.2⟩
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro I X _ f A i h; exact h.1⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro I X _ f A i h; exact h.1⟩
end GapFamilies2.Proofs
