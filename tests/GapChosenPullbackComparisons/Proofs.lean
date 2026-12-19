import GapChosenPullbackComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenPullbackComparisons.Proofs
open GapChosenPullbackComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.ChosenPullbacksAlong.pullbackMap_fst (f := A.f) (g := A.g) (f' := A.u) (g' := A.v) (γ₁ := A.a) (γ₂ := A.b) (γ₃ := A.c) A.left A.right⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.src
  let _ := A.tgt
  exact CategoryTheory.ChosenPullbacksAlong.pullbackMap_snd (f := A.f) (g := A.g) (f' := A.u) (g' := A.v) (γ₁ := A.a) (γ₂ := A.b) (γ₃ := A.c) A.left A.right⟩

end GapChosenPullbackComparisons.Proofs
