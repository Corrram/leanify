import GapUnblockJB275.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB275.Proofs
open GapUnblockJB275 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨B,F,Z,b,f,z,p,e⟩
  exact ⟨e.source_eq,e.target_eq,e.proj_toFun⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨B,F,Z,b,f,p,e⟩
  exact ⟨e.source_eq,e.target_eq,e.proj_toFun⟩⟩

end GapUnblockJB275.Proofs
