import GapUnblockJB287.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB287.Proofs
open GapUnblockJB287 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨R,S,X,Y,r,s,σ,τ,st,ts,t,u,a,b,m,n,f⟩
  exact ⟨f.continuous_toFun, f.continuous_invFun⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro @⟨R,S,X,Y,r,s,σ,τ,st,ts,a,b,m,n,f⟩
  exact f.norm_map'⟩

end GapUnblockJB287.Proofs
