import GapFiberArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFiberArrows.Proofs
open GapFiberArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact fun f h k => Pseudofunctor.Grothendieck.Hom.ext f A.2.2.2 h k⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact fun f h k => Pseudofunctor.CoGrothendieck.Hom.ext f A.2.2.2 h k⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact fun _ _ f => A.2.2.2.hom.naturality f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  let _ := A.1
  exact fun f h => CatEnrichedOrdinary.Hom.ext f A.2.2.2.2.2 h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro A x z
  exact Iff.rfl⟩

end GapFiberArrows.Proofs
