import TypeComplex.Article
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes over `ℂ`, so its
statement is Mathlib's and its proof is Mathlib's lemma.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace TypeComplex.Proofs
open TypeComplex Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, fun _ _ _ v c => smul_add c v v⟩
theorem proof1 : obligation1 := ⟨True.intro, fun _ _ _ _ _ _ _ hT c v => hT.map_smul c v⟩
theorem proof2 : obligation2 := ⟨True.intro, fun _ _ _ x c => norm_smul c x⟩
theorem proof3 : obligation3 := ⟨True.intro, fun _ _ _ _ _ h => cauchySeq_tendsto_of_complete h⟩
theorem proof4 : obligation4 := ⟨True.intro, fun _ _ _ _ ⟨p, hp⟩ => by
  subst hp
  exact p.zero_mem⟩
theorem proof5 : obligation5 := ⟨True.intro, fun _ _ _ _ x y => inner_add_left x y x⟩
theorem proof6 : obligation6 := ⟨True.intro, fun _ _ _ x y c => inner_smul_right x y c⟩
theorem proof7 : obligation7 := ⟨True.intro, fun _ _ _ x y => (inner_conj_symm x y).symm⟩
theorem proof8 : obligation8 := ⟨True.intro, fun _ _ _ x y => norm_inner_le_norm x y⟩
theorem proof9 : obligation9 := ⟨True.intro, fun _ _ _ x => by
  show inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ)
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast⟩

end TypeComplex.Proofs
