import GapBipointedExchanges.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBipointedExchanges.Proofs
open GapBipointedExchanges Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro X
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro X
  rfl⟩

end GapBipointedExchanges.Proofs
