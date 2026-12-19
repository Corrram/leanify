import GapUnblockJB1073.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1073.Proofs
open GapUnblockJB1073 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.hB
  have h : z.p.index z.i = Classical.epsilon (fun t => z.p.c t ∉ z.p.iUnionUpTo z.i ∧ z.p.R z.i ≤ z.p.τ * z.p.r t) := by
    rw [Besicovitch.TauPackage.index]
    rfl
  change z.p.c (z.p.index z.i) ∉ z.p.iUnionUpTo z.i ∧ z.p.R z.i ≤ z.p.τ * z.p.r (z.p.index z.i)
  rw [h]
  have hs : ∃ t, z.p.c t ∉ z.p.iUnionUpTo z.i ∧ z.p.R z.i ≤ z.p.τ * z.p.r t := by
    by_contra hneg
    exact (notMem_of_lt_csInf z.hi (OrderBot.bddBelow _)) hneg
  exact Classical.epsilon_spec hs⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.hB
  exact z.p.rpos _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  let _ := z.hB
  exact z.p.color_lt z.hi z.exclude⟩

end GapUnblockJB1073.Proofs
