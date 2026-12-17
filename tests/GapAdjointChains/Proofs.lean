import GapAdjointChains.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjointChains.Proofs
open GapAdjointChains Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i Q
  exact ⟨Q.2.2.2.2.2.adj₂⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i A
  exact ⟨Adjunction.mkOfHomEquiv A.2.2.2⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i A X Y f
  exact A.2.2.2.dinaturality f⟩

end GapAdjointChains.Proofs
