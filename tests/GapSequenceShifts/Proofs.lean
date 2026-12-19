import GapSequenceShifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSequenceShifts.Proofs
open GapSequenceShifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S
  let _ := S.2.2.1
  let _ := S.2.2.2.2.1
  exact ((S.2.2.2.1.isoShift S.2.2.2.2.2.1).app S.2.2.2.2.2.2).isIso_hom⟩

end GapSequenceShifts.Proofs
