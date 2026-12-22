import GapJoinInterchangeSquares.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapJoinInterchangeSquares.Proofs
open GapJoinInterchangeSquares Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  have e := CategoryTheory.Join.mapWhisker_exchange S.F S.G S.H S.K S.a S.b
  exact e⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro S
  have e := CategoryTheory.Join.mapWhisker_exchange S.F S.G S.H S.K S.a S.b
  exact fun X => CategoryTheory.NatTrans.congr_app e X⟩

end GapJoinInterchangeSquares.Proofs
