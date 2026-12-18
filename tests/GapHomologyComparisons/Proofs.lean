import GapHomologyComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHomologyComparisons.Proofs
open GapHomologyComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact A.2.hi.lift_self⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact A.2.hπ.desc_self⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  exact A.2.hι.lift_self⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC h A
  exact A.2.hp.desc_self⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC h A
  exact A.h₀.lift_self⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C hC h A
  exact A.h₃.desc_self⟩

end GapHomologyComparisons.Proofs
