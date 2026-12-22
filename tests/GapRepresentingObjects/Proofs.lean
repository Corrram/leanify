import GapRepresentingObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRepresentingObjects.Proofs
open GapRepresentingObjects Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact A.2.2.isRepresentable⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  let _ := A.2.2.isRepresentable
  exact A.2.2.isoReprX.isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A
  exact A.2.2.isCorepresentable⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A
  let _ := A.2.2.isCorepresentable
  exact A.2.2.isoCoreprX.isIso_hom⟩

end GapRepresentingObjects.Proofs
