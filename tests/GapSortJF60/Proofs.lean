import GapSortJF60.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF60.Proofs
open GapSortJF60 Leanify.Types CategoryTheory AlgebraicGeometry

/- stalksheafify -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intro E C _ J p hp F G a h; have hc : CategoryTheory.Limits.HasColimitsOfSize.{0, 0} LZAddCommGrpCatOf := inferInstanceAs (CategoryTheory.Limits.HasColimitsOfSize.{0, 0} AddCommGrpCat.{0}); exact hc, by
  unfold claim0; intro E C _ J p hp F G a h; have hc : CategoryTheory.Limits.HasColimitsOfSize.{0, 0} LZAddCommGrpCatOf := inferInstanceAs (CategoryTheory.Limits.HasColimitsOfSize.{0, 0} AddCommGrpCat.{0}); obtain ⟨_, p⟩ := p; replace hp := hp.symm; subst hp; have e : JFStalkMapOf a ⟨J, p⟩ = _ := dite_eq_left hc; delta JFStalkMapOf at e; rw [e]; have h2 : CategoryTheory.IsIso (p.presheafFiber.map (JFPreMap C a)) := CategoryTheory.GrothendieckTopology.Point.W_isInvertedBy_presheafFiber p _ h; infer_instance⟩
/- stalkiso -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intro E C _ J p hp F G a; have hc : CategoryTheory.Limits.HasColimitsOfSize.{0, 0} LZAddCommGrpCatOf := inferInstanceAs (CategoryTheory.Limits.HasColimitsOfSize.{0, 0} AddCommGrpCat.{0}); exact ⟨fun _ => hc, fun _ => hc⟩, by
  unfold claim1; intro E C _ J p hp F G a h; have hc : CategoryTheory.Limits.HasColimitsOfSize.{0, 0} LZAddCommGrpCatOf := inferInstanceAs (CategoryTheory.Limits.HasColimitsOfSize.{0, 0} AddCommGrpCat.{0}); obtain ⟨⟨i⟩, rfl⟩ := h; rw [dite_eq_left hc, dite_eq_left hc]; exact ⟨p.2.presheafFiber.mapIso (CategoryTheory.Functor.isoWhiskerLeft _ i)⟩⟩
/- skyscraper -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E C _ J p hp F G a h; obtain ⟨_, ⟨i⟩⟩ := h; obtain ⟨_, p⟩ := p; replace hp := hp.symm; subst hp; exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff i).2 (p.isSheaf_skyscraperPresheaf E)⟩

end GapSortJF60.Proofs
