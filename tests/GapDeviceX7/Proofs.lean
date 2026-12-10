import GapDeviceX7.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceX7.Proofs
open GapDeviceX7 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, h.isUniversal⟩⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intros; rename_i h; obtain ⟨c, hc, h⟩ := h; exact ⟨c, hc, ⟨h.isColimit⟩⟩⟩

end GapDeviceX7.Proofs
