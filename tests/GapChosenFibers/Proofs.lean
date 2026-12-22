import GapChosenFibers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenFibers.Proofs
open GapChosenFibers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F A _
  let _ := A.2
  intro X
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F A _
  let _ := A.2
  exact fun X => (HasFibers.inducedFunctor.natIso A.1 X).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c D d F A _ P _
  let _ := P.1.2
  exact HasFibers.proj_eq (p := P.1.1) (S := P.2.1) P.2.2⟩

end GapChosenFibers.Proofs
