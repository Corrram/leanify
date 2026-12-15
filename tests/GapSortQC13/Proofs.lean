import GapSortQC13.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC13.Proofs
open GapSortQC13 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X L h; exact h.reverse⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X L h; exact h.reverse⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X L w h; obtain ⟨S, _, M, rfl⟩ := h; rw [Language.leftQuotient_accepts_apply]; exact ⟨S, inferInstance, ⟨M.step, M.eval w, M.accept⟩, rfl⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X S _ M; have := Fintype.ofFinite S; exact ⟨S, inferInstance, M, rfl⟩⟩

end GapSortQC13.Proofs
