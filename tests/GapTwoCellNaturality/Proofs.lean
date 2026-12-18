import GapTwoCellNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTwoCellNaturality.Proofs
open GapTwoCellNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c D d F
  exact fun a => (F.mapId a).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c D d F
  exact fun {_ _ _} f g => (F.mapComp f g).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c D d F G A _
  exact fun {_ _ _ _} h => A.2.2.naturality_naturality h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c D d F G A _
  exact fun {_ _ _ _} h => A.2.2.naturality_naturality h⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c D d F G A _
  exact fun {_ _ _ _} h => A.2.2.naturality_naturality h⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c D d F G A _
  exact fun {_ _ _ _} h => A.2.2.naturality_naturality h⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro C c D d F G A _
  exact fun {_ _ _ _} h => A.2.2.naturality_naturality h⟩

end GapTwoCellNaturality.Proofs
