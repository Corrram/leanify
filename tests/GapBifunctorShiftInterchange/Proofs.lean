import GapBifunctorShiftInterchange.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBifunctorShiftInterchange.Proofs
open GapBifunctorShiftInterchange Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.1.s
  let _ := A.1.t
  let _ := A.1.u
  let _ := A.2
  exact ((A.1.G.flip.obj A.1.Y).commShiftIso A.1.m).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.1.s
  let _ := A.1.t
  let _ := A.1.u
  let _ := A.2
  exact ((A.1.G.obj A.1.X).commShiftIso A.1.n).hom_inv_id⟩

end GapBifunctorShiftInterchange.Proofs
