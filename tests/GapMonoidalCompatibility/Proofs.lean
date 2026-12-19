import GapMonoidalCompatibility.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapMonoidalCompatibility.Proofs
open GapMonoidalCompatibility Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  let _ := S.2.1
  let _ := S.2.2.2
  let _ := S.2.2.1.toAdjunction.rightAdjointLaxMonoidal
  exact (inferInstance : S.2.2.1.toAdjunction.IsMonoidal)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  assumption⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S
  let _ := S.2.1
  let _ := S.2.2.2.2.2
  let _ := S.2.2.2.2.1.rightAdjointLaxMonoidal
  show S.2.2.2.2.1.IsMonoidal
  infer_instance⟩

end GapMonoidalCompatibility.Proofs
