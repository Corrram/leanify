import GapConicalPullbackTests.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapConicalPullbackTests.Proofs
open GapConicalPullbackTests Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.m
  let _ := A.e
  let _ := A.h
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.h
  exact (CategoryTheory.Functor.weightedLimFlipObjIso.{0} A.F).hom_inv_id_app (Opposite.op A.W)⟩

end GapConicalPullbackTests.Proofs
