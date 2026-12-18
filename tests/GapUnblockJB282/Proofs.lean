import GapUnblockJB282.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB282.Proofs
open GapUnblockJB282 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,L,l,E,F,k,e,ne,f,nf,σ,T,s⟩
  exact s.nnnorm.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨K,E,k,e,ne,d⟩
  exact d.e_ne_zero⟩

end GapUnblockJB282.Proofs
