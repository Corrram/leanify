import GapStageIndices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStageIndices.Proofs
open GapStageIndices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact fun r hr pq => by infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact fun pq => by infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro J l D
  let _ := D.succ
  exact D.d.map_lift⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro M m A
  exact A.2.2.2.2.2.h₃⟩

end GapStageIndices.Proofs
