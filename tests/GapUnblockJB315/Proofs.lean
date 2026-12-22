import GapUnblockJB315.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB315.Proofs
open GapUnblockJB315 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f h
  exact SSet.innerHornInclusions_le_monomorphisms f.2.2 h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p h
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X w _
  exact congrArg (fun f => (⟨SSet.stdSimplex.obj (SimplexCategory.mk w.2.1),w.1,f⟩ : JBSimplicialArrowOf)) w.2.2.2.2.2.2.2.δ_succ_castSucc_map⟩

end GapUnblockJB315.Proofs
