import GapFilteredDiagrams.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFilteredDiagrams.Proofs
open GapFilteredDiagrams Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A i
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i S h X
  exact (S.2.obj X).one_mem⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c p A
  exact Nat.cast_nonneg _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c p A
  exact Nat.cast_nonneg _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC h A
  exact fun _ h => GradedNatTrans.ext (funext h)⟩

end GapFilteredDiagrams.Proofs
