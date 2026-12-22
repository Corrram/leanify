import GapUnblockJB301.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB301.Proofs
open GapUnblockJB301 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨C,c,X,Y,P,f,g,H⟩
  exact ⟨H.h₀,H.h₁⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨C,c,X,Y,P,f,g,H⟩
  exact ⟨P.i₀_π,P.i₁_π⟩⟩

end GapUnblockJB301.Proofs
