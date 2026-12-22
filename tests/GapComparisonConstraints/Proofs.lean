import GapComparisonConstraints.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapComparisonConstraints.Proofs
open GapComparisonConstraints Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro B b C c F A _
  exact fun X => A.2.mapIdIso_inv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro B b C c F A _
  exact fun {_ _ _} f g => A.2.mapCompIso_inv f g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro B b C c F G A _ P _
  exact fun {_ _} f => P.2.naturality_hom f⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro B b C c F A _
  exact fun X => A.2.mapIdIso_hom⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro B b C c F A _
  exact fun {_ _ _} f g => A.2.mapCompIso_hom f g⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro B b C c F G A _ P _
  exact fun {_ _} f => P.2.naturality_hom f⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro B b C c A
  exact fun {_ _} f => A.map₂_id f⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  intro B b C c A
  exact fun {_ _} f => A.map₂_id f⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  intro B b C c A
  exact fun {_ _ _ _ _} e g => A.mapComp_naturality_left e g⟩

theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  intro B b C c A
  exact fun {_ _ _} f g => (A.mapComp f g).isIso_hom⟩

end GapComparisonConstraints.Proofs
