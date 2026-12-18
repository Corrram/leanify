import GapUnblockJB248.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB248.Proofs
open GapUnblockJB248 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro T
  let := T.cat
  let := T.free
  let := T.arb
  exact IsFreeGroupoid.SpanningTree.treeHom_root T.T⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.t.cat
  let := p.t.free
  let := p.t.arb
  exact congrArg (fun x => (⟨p.t,JBSpanningRoot p.t,p.a,x⟩ : JBTreeArrowOf)) (IsFreeGroupoid.SpanningTree.treeHom_eq p.t.T p.p).symm⟩

end GapUnblockJB248.Proofs
