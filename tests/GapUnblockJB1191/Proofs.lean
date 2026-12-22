import GapUnblockJB1191.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1191.Proofs
open GapUnblockJB1191 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.pos
  exact ((AddCircle.measurableEquivIco z.T z.a) z.x).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.pos
  exact z.hf.comp (AddCircle.measurableEquivIoc z.T z.a).symm.measurable⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.pos
  exact z.hf.comp (AddCircle.measurableEquivIco z.T z.a).symm.measurable⟩

end GapUnblockJB1191.Proofs
