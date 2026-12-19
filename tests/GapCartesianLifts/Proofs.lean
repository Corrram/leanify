import GapCartesianLifts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCartesianLifts.Proofs
open GapCartesianLifts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  let _ : S.p.IsStronglyCartesian S.f S.u := h
  show S.p.IsCartesian S.f S.u
  infer_instance⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S h
  let _ : S.p.IsCartesian S.f S.u := h
  show S.p.IsHomLift S.f S.u
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S h
  let _ : S.p.IsStronglyCocartesian S.f S.u := h
  show S.p.IsCocartesian S.f S.u
  infer_instance⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S h
  let _ : S.p.IsCocartesian S.f S.u := h
  show S.p.IsHomLift S.f S.u
  infer_instance⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c S
  let _ := S.first
  let _ := S.second
  exact Functor.IsCartesian.fac S.p S.f S.u S.v⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c S
  let _ := S.first
  let _ := S.second
  exact Functor.IsCocartesian.fac S.p S.f S.u S.v⟩

end GapCartesianLifts.Proofs
