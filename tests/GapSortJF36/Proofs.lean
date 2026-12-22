import GapSortJF36.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF36.Proofs
open GapSortJF36 Leanify.Types CategoryTheory

/- algrestrictiso -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim0; intros; rename_i h; have := h; infer_instance⟩
/- algrestrictobject -/
theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; constructor; (show Leanify.Types.IsRingHom _; assumption); intro; show Leanify.Types.IsRingHom _; assumption, by
  unfold claim1; intros; rename_i h; obtain ⟨⟨i⟩, rfl, rfl⟩ := h; exact ⟨(JFAlgRestrictFunctor _).mapIso i⟩⟩

end GapSortJF36.Proofs
