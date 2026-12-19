import GapUnblockJB1583.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1583.Proofs
open GapUnblockJB1583 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  exact fun _ => ⟨fun h i => congrFun h i, fun h => funext h⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.comp
  let _ := z.t2
  let _ := z.fin
  let σ := fun _ : z.ι => E
  exact fun _ h => congrFun h z.i⟩

end GapUnblockJB1583.Proofs
