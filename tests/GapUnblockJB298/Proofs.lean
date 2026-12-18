import GapUnblockJB298.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB298.Proofs
open GapUnblockJB298 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨X,C,cat,A,H,f,cc,cl,F,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨X,C,cat,A,H,f,cc,cl,F,b,g⟩
  rfl⟩

end GapUnblockJB298.Proofs
