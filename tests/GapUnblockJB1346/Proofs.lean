import GapUnblockJB1346.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1346.Proofs
open GapUnblockJB1346 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.A.transpose.toQuiver
  exact congrArg (fun n : ℕ => (n : ℝ)) (Quiver.Path.length_comp (Matrix.transposePath (A := z.A) z.q) (Matrix.transposePath (A := z.A) z.p))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ⟨(Matrix.transposePath (A := z.A) z.p)⟩⟩

end GapUnblockJB1346.Proofs
