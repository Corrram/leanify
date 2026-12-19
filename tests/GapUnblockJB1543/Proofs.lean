import GapUnblockJB1543.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1543.Proofs
open GapUnblockJB1543 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.comp
  let _ := z.t2
  let _ := z.td
  exact congrFun (ultrafilter_extend_extends (id : E → E)) z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  let _ := z.t2
  let _ := z.td
  exact fun y => ⟨(pure y : Ultrafilter E), congrFun (ultrafilter_extend_extends (id : E → E)) y⟩⟩

end GapUnblockJB1543.Proofs
