import GapBiproductMatrices.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductMatrices.Proofs
open GapBiproductMatrices Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c z b A
  obtain ⟨B, m⟩ := A
  let _ := B.fi
  let _ := B.fj
  exact congrArg (Sigma.mk B) (funext fun i => funext fun j => CategoryTheory.Limits.biproduct.matrix_components m i j)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c z b A
  obtain ⟨B, m⟩ := A
  let _ := B.fi
  let _ := B.fj
  exact congrArg (Sigma.mk B) (CategoryTheory.Limits.biproduct.components_matrix m)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c z b A
  obtain ⟨B, m⟩ := A
  let _ := B.fi
  let _ := B.fj
  exact (Function.bijective_iff_existsUnique _).mp (CategoryTheory.Limits.biproduct.matrixEquiv (f := B.f) (g := B.g)).bijective m⟩

end GapBiproductMatrices.Proofs
