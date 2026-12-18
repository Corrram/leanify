import GapUnblockJB236.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB236.Proofs
open GapUnblockJB236 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro u
  let := u.cat
  exact u.u.property u.f.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro ⟨p,q,n,s⟩
  exact congrArg (fun x => (⟨p,q,n,x⟩ : JBGridSimplexOf)) ((SSet.prodStdSimplex.objEquiv.{0} (p := p) (q := q) (n := n)).symm_apply_apply s)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro ⟨p,q,n,c⟩
  exact congrArg (fun x => (⟨p,q,n,x⟩ : JBGridChainOf)) ((SSet.prodStdSimplex.objEquiv.{0} (p := p) (q := q) (n := n)).apply_symm_apply c)⟩

end GapUnblockJB236.Proofs
