import GapCycleComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCycleComparisons.Proofs
open GapCycleComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c z h S
  change Mono S.iCycles
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c z h S
  change Epi S.pOpcycles
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c z h S
  change Epi S.leftHomologyπ
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c z h S
  change Mono S.rightHomologyι
  infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c z h S
  infer_instance⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c z h S
  infer_instance⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C c z h S
  infer_instance⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro C c z h S
  infer_instance⟩

end GapCycleComparisons.Proofs
