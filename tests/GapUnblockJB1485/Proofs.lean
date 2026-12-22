import GapUnblockJB1485.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1485.Proofs
open GapUnblockJB1485 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.dec
  let _ := z.pre
  exact Function.locallyFinsupp.map_id (w := fun _ : E => (1 : ℝ)) (c := (Function.locallyFinsuppWithin.single z.x z.c)) (fun _ => rfl)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.dec
  let _ := z.pre
  exact (congrArg (fun f : Function.locallyFinsupp E ℝ => f z.x) (Function.locallyFinsupp.map_id (w := fun _ : E => (1 : ℝ)) (c := (Function.locallyFinsuppWithin.single z.x z.c)) (fun _ => rfl))).trans (Function.locallyFinsuppWithin.single_apply.trans (ite_eq_left rfl))⟩

end GapUnblockJB1485.Proofs
