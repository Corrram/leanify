import GapShiftComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftComparisons.Proofs
open GapShiftComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.add_zero_hom_app⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact fun X Y Z => ((A.2.2.2.2.adj X).homEquiv Y Z).bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  let _ := A.1.s
  exact A.2.hε⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i F i
  exact F.shiftIso_zero i⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC h A
  rcases A with ⟨D,E,s,t,u,⟨a⟩,F,b⟩
  exact fun X => ⟨b.commShiftObj X⟩⟩

end GapShiftComparisons.Proofs
