import GapInternalOperations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapInternalOperations.Proofs
open GapInternalOperations Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A
  exact epi_of_epi_fac (MonObj.one_mul A.X)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A
  exact epi_of_epi_fac (AddMonObj.zero_add A.X)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A
  exact mono_of_mono_fac (ComonObj.counit_comul A.X)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i A
  exact epi_of_epi_fac (MonObj.one_mul A.X)⟩

end GapInternalOperations.Proofs
