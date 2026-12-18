import GapComplexComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapComplexComponents.Proofs
open GapComplexComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC h A
  exact A.2.2.homotopyHomInvId.comm₂⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact A.2.2.homotopyInvHomId.comm₂⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  exact fun f h i j => ShortComplex.Hom.ext h i j⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  rename_i h i j
  exact Pretriangulated.TriangleMorphism.ext h i j⟩

end GapComplexComponents.Proofs
