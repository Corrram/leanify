import GapUnblockJB57.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB57.Proofs
open GapUnblockJB57 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ X J E ⟨_, rfl⟩
  exact E.2.2.mem₀⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X U _
  exact ⟨rfl, rfl⟩⟩

end GapUnblockJB57.Proofs
