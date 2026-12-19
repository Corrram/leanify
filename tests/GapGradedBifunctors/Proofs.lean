import GapGradedBifunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGradedBifunctors.Proofs
open GapGradedBifunctors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c h S
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c h S
  exact GradedObject.ι_mapBifunctorMapObjDesc (F := S.F) (p := S.p) (X := S.X) (Y := S.Y) S.legs S.i S.j rfl⟩

end GapGradedBifunctors.Proofs
