import GapAdjunctionTriangles.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjunctionTriangles.Proofs
open GapAdjunctionTriangles Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.adj₁.left_triangle_components⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.2.adj₂.left_triangle_components⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact A.2.2.2.2.2.adj₃.left_triangle_components⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact fun X Y => (A.2.2.2.homEquiv X Y).bijective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C hC A
  exact fun _ _ _ => A.2.2.2.homEquiv_unit⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C hC A
  exact fun _ _ _ => A.2.2.2.homEquiv_counit⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C hC A
  exact (Adjunction.mkOfUnitCounit A.2.2.2).left_triangle_components⟩

end GapAdjunctionTriangles.Proofs
