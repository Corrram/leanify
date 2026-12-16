import GapSortJF8.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF8.Proofs
open GapSortJF8 Leanify.Types CategoryTheory

/- localtargetiso -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ W K h; have := h; exact (inferInstance : (JFMorPropertyOf W).RespectsIso)⟩
/- localsourceiso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ W K h; have := h; exact (inferInstance : (JFMorPropertyOf W).RespectsIso)⟩
/- objlocal -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ A K X Y h hX; have := h; exact CategoryTheory.ObjectProperty.prop_of_iso (fun X => X ∈ A) hX.2.some hX.1⟩
/- comapisos -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ D _ K L F h; obtain ⟨h, rfl⟩ := h; have := h; exact inferInstanceAs (CategoryTheory.Precoverage.HasIsos _)⟩
/- coverstop -/
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intros; rename_i h hX; exact fun W => h _ (hX W)⟩

end GapSortJF8.Proofs
