import GapCatJD46.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCatJD46.Proofs
open GapCatJD46 Leanify.Types CategoryTheory

/- retracttrans -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro C _ X Y Z ⟨⟨h⟩, ⟨k⟩⟩
  exact ⟨h.trans k⟩⟩
/- retractinj -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro C _ X Y _ ⟨⟨h⟩, hY⟩
  exact ⟨fun g f _ => ⟨Injective.factorThru (g ≫ h.i) f ≫ h.r, by simp⟩⟩⟩
/- retractproj -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro C _ X Y _ ⟨⟨h⟩, hY⟩
  exact ⟨fun f e _ => ⟨h.i ≫ Projective.factorThru (h.r ≫ f) e, by simp⟩⟩⟩
/- retractiso -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro C _ X Y _ ⟨e⟩
  exact ⟨Retract.ofIso e⟩⟩
/- retractviacomp -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro C _ X Y i r ⟨h, hi, hr⟩
  cases hi
  cases hr
  exact h.retract⟩
/- retractviamono -/
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro C _ X Y i r ⟨h, hi, hr⟩
  cases hi
  cases hr
  exact (inferInstanceAs (Mono h.i))⟩
/- retractviaepi -/
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  rintro C _ X Y i r ⟨h, hi, hr⟩
  cases hi
  cases hr
  exact (inferInstanceAs (Epi h.r))⟩
/- retractviaretract -/
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7
  rintro C _ X Y i r ⟨h, hi, hr⟩
  cases hi
  cases hr
  exact ⟨h⟩⟩
/- retractmap -/
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8
  rintro C _ D _ F X Y ⟨h⟩
  exact ⟨h.map F⟩⟩
/- retractarriso -/
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9
  rintro C _ X Y Z W f g ⟨⟨h⟩, hg⟩
  exact (MorphismProperty.isomorphisms C).of_retract h hg⟩
/- retractarrmono -/
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10
  rintro C _ X Y Z W f g ⟨⟨h⟩, hg⟩
  exact (MorphismProperty.monomorphisms C).of_retract h hg⟩

end GapCatJD46.Proofs
