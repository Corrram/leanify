import GapUnblockJA43.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJA43.Proofs
open GapUnblockJA43 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro R _ X _ _ f x y ⟨rfl, rfl⟩; simp⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ _ x y ⟨rfl, rfl, hxy⟩ h; classical
  have h' := congrArg (FreeRing.lift (fun z : X => if z = x then (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) else !![0, 0; 1, 0])) h
  have := congrFun (congrFun h' 0) 0; simp [Ne.symm hxy, Matrix.mul_apply] at this⟩
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X Y g x _ rfl; simp⟩

end GapUnblockJA43.Proofs
