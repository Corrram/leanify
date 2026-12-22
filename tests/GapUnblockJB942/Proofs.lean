import GapUnblockJB942.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB942.Proofs
open GapUnblockJB942 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact congrArg (fun p : Path z.a z.d => p z.t) (Path.Homotopy.eval_zero _) ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact Path.Homotopy.eval_one _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact Path.Homotopy.target _ _⟩

end GapUnblockJB942.Proofs
