import GapObjectPresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapObjectPresentations.Proofs
open GapObjectPresentations Leanify.Types CategoryTheory

theorem projEpi {C : Type} [Leanify.Types.SmallCategory C] (P : JFPDnProjectiveOf C) :
    Epi (JFPDnProjectiveArrowOf P) := P.2.epi
theorem injMono {C : Type} [Leanify.Types.SmallCategory C] (P : JFPDnInjectiveOf C) :
    Mono (JFPDnInjectiveArrowOf P) := P.2.mono
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply projEpi⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply injMono⟩

end GapObjectPresentations.Proofs
