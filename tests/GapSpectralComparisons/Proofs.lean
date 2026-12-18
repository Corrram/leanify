import GapSpectralComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpectralComparisons.Proofs
open GapSpectralComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i A
  exact A.le_monotone⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A
  exact A.ge_antitone⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A
  exact A.o.comm₃⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i A
  exact A.o.comm₃⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  rename_i A i j k f g
  exact A.2.2.2.comm f g⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intros
  rename_i E n A
  exact E.exact₁' n (n+1) rfl A⟩

end GapSpectralComparisons.Proofs
