import GapUnblockJB6.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB6.Proofs
open GapUnblockJB6 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro E _ _ p ⟨q, rfl⟩ x y; exact map_sub_le_add q x y⟩
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; exact fun E _ _ y hy _ _ _ _ _ => hy, by
  unfold claim1; intro E _ _ p hp x y r B hB
  rw [hB, dite_eq_left hp, Seminorm.mem_ball, congrFun (Classical.choose_spec hp)]⟩
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; exact fun E _ _ y hy _ _ _ _ _ => hy, by
  unfold claim2; intro E _ _ p hp x y r B hB
  rw [hB, dite_eq_left hp, Seminorm.mem_closedBall, congrFun (Classical.choose_spec hp)]⟩
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro K _ E _ _ p x y ⟨q, rfl⟩; exact map_sub_le_add q x y⟩
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro R _ p ⟨q, rfl⟩ x y; exact map_mul_le_mul q x y⟩
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; exact fun R _ y hy _ _ => hy, by
  unfold claim5; intro R _ p hp x a ha; rw [dite_eq_left hp] at ha; subst ha
  exact (smoothingFun_le_self _ x).trans_eq (congrFun (Classical.choose_spec hp) x)⟩

end GapUnblockJB6.Proofs
