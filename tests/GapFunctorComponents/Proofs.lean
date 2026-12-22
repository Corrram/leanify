import GapFunctorComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorComponents.Proofs
open GapFunctorComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.app_η⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact A.2.2.app_ε⟩

end GapFunctorComponents.Proofs
