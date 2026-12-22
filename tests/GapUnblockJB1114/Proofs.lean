import GapUnblockJB1114.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1114.Proofs
open GapUnblockJB1114 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hX
  exact congrArg z.w (_root_.Convexity.StdSimplex.affineMapMk_single (R := ℝ) z.f z.i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hX
  apply _root_.Convexity.StdSimplex.affineMap_ext
  intro i
  exact _root_.Convexity.StdSimplex.affineMapMk_single (R := ℝ) (fun _ : z.J ↦ z.f z.i) i⟩

end GapUnblockJB1114.Proofs
