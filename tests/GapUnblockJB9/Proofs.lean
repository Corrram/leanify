import GapUnblockJB9.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB9.Proofs
open GapUnblockJB9 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ Y _ i x y; congr 1
  exact ConnectedComponents.coe_eq_coe.2 (by rw [PreconnectedSpace.connectedComponent_eq_univ, PreconnectedSpace.connectedComponent_eq_univ])⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ R ⟨S, hS⟩ x y h; exact (hS y x).1 (S.toSetoid.symm' ((hS x y).2 h))⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X _ T _ _ _ f s t x ⟨g, rfl⟩; exact g.map_add s t x⟩
theorem proof3 : obligation3 := ⟨by
  unfold meaningful3; exact fun X _ T _ _ _ z s t a h => fun _ => h, by
  unfold claim3; intro X _ T _ _ _ f x t A hf hA; rw [hA, dite_eq_left hf]
  exact ⟨t, congrFun (congrFun (Classical.choose_spec hf) t) x⟩⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro G _ _ _ N ⟨U, rfl⟩; exact U.toOpenSubgroup.isClosed⟩

end GapUnblockJB9.Proofs
