import GapMonoidalTransport.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoidalTransport.Proofs
open GapMonoidalTransport Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i X
  let _ := X.1.loc
  let _ := Localization.essSurj X.1.L X.1.W
  exact Functor.EssSurj.mem_essImage X.1.L (X.2 : X.1.D)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i X
  exact ⟨_,⟨X.2.1.counitIso.app (X.2.2 : X.1)⟩⟩⟩

end GapMonoidalTransport.Proofs
