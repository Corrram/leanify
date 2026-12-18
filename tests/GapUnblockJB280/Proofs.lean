import GapUnblockJB280.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB280.Proofs
open GapUnblockJB280 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨A,H,B,F,E,a,na,h,I,n,t,c,f,nf,total,top,add,modR,ad,sm,fb,vb,g,b,v,w⟩
  exact g.symm b w v⟩

end GapUnblockJB280.Proofs
