import GapOrderCategoryArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapOrderCategoryArrows.Proofs
open GapOrderCategoryArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A g h
  exact FinBddDistLat.ext (f := g) (g := A.2.2) h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A g h
  exact Preord.ext (f := g) (g := A.2.2) h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro A g h
  exact PartOrd.ext (f := g) (g := A.2.2) h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro A g h
  exact PartOrdEmb.ext (f := g) (g := A.2.2) h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro A g h
  exact Lat.ext (f := g) (g := A.2.2) h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro A g h
  exact DistLat.ext (f := g) (g := A.2.2) h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro A g h
  exact BddOrd.ext (f := g) (g := A.2.2) h⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro A g h
  exact BddLat.ext (f := g) (g := A.2.2) h⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro A g h
  exact BddDistLat.ext (f := g) (g := A.2.2) h⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro A g h
  exact BoolAlg.ext (f := g) (g := A.2.2) h⟩

theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  intro A g h
  exact HeytAlg.ext (f := g) (g := A.2.2) h⟩

theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11
  intro A g h
  exact Frm.ext (f := g) (g := A.2.2) h⟩

theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12
  intro A g h
  exact LinOrd.ext (f := g) (g := A.2.2) h⟩

end GapOrderCategoryArrows.Proofs
