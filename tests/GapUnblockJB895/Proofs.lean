import GapUnblockJB895.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB895.Proofs
open GapUnblockJB895 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z h
  exact ⟨(Matrix.invertibleEquivFromBlocks₁₁Invertible _ _ _ _).nonempty_congr, (Matrix.invertibleEquivFromBlocks₁₁Invertible z.A z.B z.C z.D).bijective⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z h
  exact ⟨(Matrix.invertibleEquivFromBlocks₂₂Invertible _ _ _ _).nonempty_congr, (Matrix.invertibleEquivFromBlocks₂₂Invertible z.A z.B z.C z.D).bijective⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact ⟨(Matrix.invertibleEquivDetInvertible (Matrix.fromBlocks z.A z.B z.C z.D)).nonempty_congr, (Matrix.invertibleEquivDetInvertible (Matrix.fromBlocks z.A z.B z.C z.D)).bijective⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ z
  exact ⟨(Matrix.transposeInvertibleEquivInvertible (Matrix.fromBlocks z.A z.B z.C z.D)).nonempty_congr, (Matrix.transposeInvertibleEquivInvertible (Matrix.fromBlocks z.A z.B z.C z.D)).bijective⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro K _ z
  exact ⟨(Matrix.submatrixEquivInvertibleEquivInvertible z.A z.r z.c).nonempty_congr, (Matrix.submatrixEquivInvertibleEquivInvertible z.A z.r z.c).bijective⟩⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro K _ z
  exact ⟨(Matrix.diagonalInvertibleEquivInvertible z.A.diag).nonempty_congr, (Matrix.diagonalInvertibleEquivInvertible z.A.diag).bijective⟩⟩

end GapUnblockJB895.Proofs
