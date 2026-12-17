import GapWideArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWideArrows.Proofs
open GapWideArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i X
  let _ := X.1.mult
  exact X.1.P.id_mem X.2.obj⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i f
  let _ := f.1.mult
  exact f.2.2.2.2.2.property⟩

end GapWideArrows.Proofs
