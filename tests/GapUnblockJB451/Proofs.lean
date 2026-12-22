import GapUnblockJB451.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB451.Proofs
open GapUnblockJB451 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.f.changeOrigin_eval p.bound⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  apply lt_of_lt_of_le _ (p.f.changeOrigin_radius (x := p.x))
  exact tsub_pos_of_lt (lt_of_le_of_lt (le_add_right le_rfl) p.bound)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact p.radius_le_radius_derivSeries⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  exact p.1.le_changeOriginSeries_radius p.2⟩

end GapUnblockJB451.Proofs
