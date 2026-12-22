import GapUnblockJB999.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB999.Proofs
open GapUnblockJB999 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hR
  let _ := z.hA
  exact CliffordAlgebra.ofBaseChangeAux_ι _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hR
  let _ := z.hA
  exact CliffordAlgebra.toBaseChange_ι _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hR
  let _ := z.hA
  exact CliffordAlgebra.ofBaseChange_tmul_ι _ _ _ _⟩

end GapUnblockJB999.Proofs
