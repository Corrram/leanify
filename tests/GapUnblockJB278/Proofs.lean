import GapUnblockJB278.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB278.Proofs
open GapUnblockJB278 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,E,H,M,k,e,n,h,I,m,c,p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨K,E,H,k,e,n,h,I⟩
  exact I.source_eq⟩

end GapUnblockJB278.Proofs
