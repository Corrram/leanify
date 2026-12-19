import GapReflectionTransposition.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapReflectionTransposition.Proofs
open GapReflectionTransposition Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.h
  exact (CategoryTheory.Reflective.adj (R := A.i) |>.homEquiv A.X A.Y).symm_apply_apply A.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  let _ := A.h
  exact (CategoryTheory.Coreflective.adj (L := A.i) |>.homEquiv A.X A.Y).apply_symm_apply A.f⟩

end GapReflectionTransposition.Proofs
