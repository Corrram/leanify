import GapMarkedObjects.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMarkedObjects.Proofs
open GapMarkedObjects Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c m M
  exact M.2.2.middle_assoc⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X
  exact ⟨_,_,rfl,rfl,X.toTwoPointing.fst_ne_snd⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X h
  exact ⟨_,_,h⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A
  infer_instance⟩

end GapMarkedObjects.Proofs
