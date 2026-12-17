import GapOrdFunJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapOrdFunJC3.Proofs
open GapOrdFunJC3 Leanify.Types

-- e4partialcomp
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro F rfl; exact partialFunEquivPointed.essSurj_functor⟩

-- e4graph
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro F rfl; with_unfolding_all exact CategoryTheory.RelCat.graphFunctor_faithful.{0}⟩

-- e4bipfst
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro F U rfl rfl; exact ⟨pointedToBipointedFstBipointedToPointedFstAdjunction⟩⟩

-- e4bipsnd
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro F U rfl rfl; exact ⟨pointedToBipointedSndBipointedToPointedSndAdjunction⟩⟩

-- e4locale
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro F U rfl rfl; exact ⟨Locale.adjunctionTopToLocalePT⟩⟩

-- e4spec
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro F rfl; exact ⟨fun {_ _} a b h => by ext x; exact congrArg (fun k => k.hom x) h⟩⟩

-- e4stone
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro F G rfl rfl; exact ⟨boolRingCatEquivBoolAlg.toAdjunction⟩⟩

-- e4stone
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro F rfl; exact ⟨boolRingCatEquivBoolAlg.fullyFaithfulFunctor⟩⟩

-- f4bool
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro F G H rfl rfl rfl; rfl⟩

-- f4square
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro F G H K rfl rfl rfl rfl; rfl⟩

-- f4dist
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro F G H K rfl rfl rfl rfl; rfl⟩

-- f4lin
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; rintro F G rfl rfl; exact ⟨⟨{ preimage := fun f => LinOrd.ofHom (OrderHom.ofClass f.hom), map_preimage := fun _ => by ext; rfl, preimage_map := fun _ => by ext; rfl }⟩, ⟨{ preimage := fun f => NonemptyFinLinOrd.ofHom f.hom, map_preimage := fun _ => by ext; rfl, preimage_map := fun _ => by ext; rfl }⟩⟩⟩

end GapOrdFunJC3.Proofs
