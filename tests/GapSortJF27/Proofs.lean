import GapSortJF27.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF27.Proofs
open GapSortJF27 Leanify.Types CategoryTheory

/- sheafifymapiso -/
theorem proof0 : obligation0 := ⟨by unfold meaningful0; intros; rename_i h; exact h.1, by
  unfold claim0; intro C _ A _ J F G α h; have := h.1
  have e := (CategoryTheory.GrothendieckTopology.W_iff J (JFPreMap C α)).1 h.2
  have e2 : IsIso (CategoryTheory.sheafifyMap J (JFPreMap C α)) := inferInstanceAs (IsIso ((CategoryTheory.sheafToPresheaf J A).map ((CategoryTheory.presheafToSheaf J A).map (JFPreMap C α))))
  refine VDDite (fun f => IsIso f) ⟨uop_built, h.1⟩ ?_; infer_instance⟩
/- separatediso -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ A _ _ J F G α h X S hS x y e; have := h.1
  have k := h.2 X S hS ((CategoryTheory.inv (JFPreMap C α)).app _ x) ((CategoryTheory.inv (JFPreMap C α)).app _ y) fun Y f hf => by
    rw [← CategoryTheory.NatTrans.naturality_apply, ← CategoryTheory.NatTrans.naturality_apply, e Y f hf]
  have k2 := congrArg ((JFPreMap C α).app _) k
  simpa [← CategoryTheory.comp_apply, ← CategoryTheory.NatTrans.comp_app] using k2⟩

end GapSortJF27.Proofs
