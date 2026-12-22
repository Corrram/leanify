import GapOrderJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrderJC3.Proofs
open GapOrderJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro L _ A; exact isSublattice_latticeClosure⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ A B hB C hC x hx; exact (hC x).2 (absConvexHull_subset_closedAbsConvexHull ((hB x).1 hx))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ A; exact closedConvexHull_eq_closure_convexHull⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ c hc x; obtain ⟨c, rfl⟩ := hc; exact c.le_closure x⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ A; exact ⟨fun h => h.upperClosure, fun h => h ▸ (upperClosure A).upper⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro X _ a; exact congrArg _ (lowerClosure_singleton a)⟩

end GapOrderJC3.Proofs
