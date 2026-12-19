import GapUnblockJB738.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB738.Proofs
open GapUnblockJB738 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.t
  let _ := z.q
  exact genericPoints.isGenericPoint_ofComponent z.C⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.t
  let _ := z.q
  exact congrArg (fun C => { z with C := C }) (genericPoints.component_ofComponent z.C)⟩

end GapUnblockJB738.Proofs
