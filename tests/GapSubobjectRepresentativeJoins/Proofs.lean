import GapSubobjectRepresentativeJoins.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSubobjectRepresentativeJoins.Proofs
open GapSubobjectRepresentativeJoins Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.i
  let := S.b
  exact ⟨(MonoOver.leSupLeft S.A S.B).hom.w, (MonoOver.leSupRight S.A S.B).hom.w⟩⟩

end GapSubobjectRepresentativeJoins.Proofs
