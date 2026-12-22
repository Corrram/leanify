import GapFunctorialComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorialComponents.Proofs
open GapFunctorialComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.toFunctor.map_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F G A _
  exact fun {_ _} f => A.2.2.toNatTrans.naturality f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c D d F A _
  exact fun {_ _} f => A.2.map_preimage f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro V c m A B F _
  exact F.2.2.map_id⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c D d A
  exact A.map_id⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c U A _ h i
  have := h i
  infer_instance⟩

end GapFunctorialComponents.Proofs
