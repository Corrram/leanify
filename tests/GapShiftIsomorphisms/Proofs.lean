import GapShiftIsomorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftIsomorphisms.Proofs
open GapShiftIsomorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.1.s
  exact ((shiftFunctorAdd C S.2.1 S.2.2.1).app S.2.2.2).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.1.s
  exact ((shiftFunctorAdd' C S.2.1 S.2.2.1 S.2.2.2.1.1 S.2.2.2.1.2).app S.2.2.2.2).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  let _ := S.1.s
  exact ((shiftFunctorCompIsoId C S.2.1.1 S.2.1.2 S.2.2.1.down).app S.2.2.2).isIso_hom⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S
  let _ := S.1.s
  exact ((shiftFunctorComm C S.2.1 S.2.2.1).app S.2.2.2).isIso_hom⟩

end GapShiftIsomorphisms.Proofs
