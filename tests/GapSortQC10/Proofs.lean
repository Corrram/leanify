import GapSortQC10.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC10.Proofs
open GapSortQC10 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V G H h; exact h.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V G H h; exact ⟨h.1, h.2.1⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V G H _ h; exact h.preconnected⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V G H _ h; exact fun v hv w hw e => ⟨hv, hw, h hv hw e⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro V G H _ A v e w hw; subst e; exact H.2.neighborSet_subset_verts v hw⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro V G H _ A e w hw; subst e; exact H.2.support_subset_verts hw⟩

end GapSortQC10.Proofs
