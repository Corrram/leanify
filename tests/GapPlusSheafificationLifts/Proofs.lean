import GapPlusSheafificationLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPlusSheafificationLifts.Proofs
open GapPlusSheafificationLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact (A.J.toPlusNatTrans (Type)).naturality A.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.J.plusMap_toPlus A.P⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact A.1.J.toPlus_plusLift A.1.f A.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact A.1.J.toSheafify_sheafifyLift A.1.f A.2⟩

end GapPlusSheafificationLifts.Proofs
