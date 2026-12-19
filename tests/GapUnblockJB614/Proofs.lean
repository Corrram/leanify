import GapUnblockJB614.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB614.Proofs
open GapUnblockJB614 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact AlternatingMap.alternatizeUncurryFin_curryLeft z.f.toAlternatingMap⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft z.f⟩

end GapUnblockJB614.Proofs
