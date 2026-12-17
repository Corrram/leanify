import GapOrdFunJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdFunJC1.Proofs
open GapOrdFunJC1 Leanify.Types

-- d4dualPreord
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro D X rfl; rfl⟩

-- d4dualPartOrd
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro D X rfl; rfl⟩

-- d4dualLinOrd
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro D X rfl; rfl⟩

-- d4dualLat
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro D X rfl; rfl⟩

-- d4dualDistLat
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro D X rfl; rfl⟩

-- d4dualBddOrd
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro D X rfl; rfl⟩

-- d4dualBddLat
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro D X rfl; rfl⟩

-- d4dualBddDistLat
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro D X rfl; rfl⟩

-- d4dualBoolAlg
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro D X rfl; rfl⟩

-- d4dualCompleteLat
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro D X rfl; rfl⟩

-- d4dualFinPartOrd
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro D X rfl; rfl⟩

end GapOrdFunJC1.Proofs
