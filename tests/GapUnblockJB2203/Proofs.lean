import GapUnblockJB2203.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2203.Proofs
open GapUnblockJB2203 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.q; exact congrArg (fun e => Quiver.PushQuiver.arrow (σ := z.f.toPrefunctor.obj) e) (z.f.map_id z.x)⟩

end GapUnblockJB2203.Proofs
