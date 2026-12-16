import GapSortJF28.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF28.Proofs
open GapSortJF28 Leanify.Types CategoryTheory

/- separatedcoarser -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ A _ _ J K F h X S hS x y e; exact h.2 X S (h.1 X hS) x y e⟩
/- separatedtrivial -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ A _ _ J K F h X S hS x y e; subst h
  have hS : S = ⊤ := hS; subst hS
  have := e X (𝟙 X) trivial
  simpa using this⟩
/- separatedsets -/
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ F _ _ J K h; subst h
  have k := (CategoryTheory.Sheaf.sheaf_for_finestTopology {VDPre C F} (Set.mem_singleton _)).isSeparated
  rwa [CategoryTheory.Sheaf.finestTopology, Set.image_singleton, sInf_singleton] at k⟩
/- finestsheaf -/
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros; rename_i h; obtain ⟨rfl, rfl⟩ := h; exact CategoryTheory.GrothendieckTopology.trivial_eq_bot.le.trans bot_le⟩

end GapSortJF28.Proofs
