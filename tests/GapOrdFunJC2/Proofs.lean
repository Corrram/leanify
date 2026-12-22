import GapOrdFunJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdFunJC2.Proofs
open GapOrdFunJC2 Leanify.Types

-- d4dualFinBddDistLat
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro D X rfl; rfl⟩

-- d4dualFinBoolAlg
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro D X rfl; rfl⟩

-- d4dualFinLinOrd
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro D X rfl; rfl⟩

-- d4dualPartOrdEmb
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro D X rfl; rfl⟩

-- d4adj
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro D rfl; exact ⟨Lat.dualEquiv.fullyFaithfulFunctor⟩⟩

-- d4adj
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro D rfl; exact ⟨Lat.dualEquiv.toAdjunction⟩⟩

-- d4semi
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro D E rfl rfl; exact ⟨SemilatSupCatEquivSemilatInfCat.toAdjunction⟩⟩

-- e4anti
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro A U rfl rfl; exact ⟨preordToPartOrdForgetAdjunction⟩⟩

-- e4anti
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro F rfl; exact ⟨{ preimage := fun f => PartOrd.ofHom f.hom, map_preimage := fun _ => by ext; rfl, preimage_map := fun _ => by ext; rfl }⟩⟩

-- e4free
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro F U rfl rfl; exact ⟨latToBddLatForgetAdjunction⟩⟩

-- e4pointed
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro F U rfl rfl; with_unfolding_all exact ⟨typeToPointedForgetAdjunction⟩⟩

-- e4partial
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro F rfl; exact ⟨partialFunEquivPointed.fullyFaithfulFunctor⟩⟩

-- e4partial
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; rintro F rfl; with_unfolding_all exact instFaithfulPartialFunTypeToPartialFun.{0}⟩

-- e4removing
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro F rfl; exact ⟨partialFunEquivPointed.fullyFaithfulInverse⟩⟩

-- e4removing
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro F G rfl rfl; exact ⟨partialFunEquivPointed.toAdjunction⟩⟩

end GapOrdFunJC2.Proofs
