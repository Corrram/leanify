import GapBaseJC3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapBaseJC3.Proofs
open GapBaseJC3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V E G _ s F hF h; subst h; exact hF.nonempty⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V E G _ s A e h; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; exact Graph.isBond_singleton_iff_isBridge.symm⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V E G hG W H _ a _ b _; rw [hG.1]; exact Set.subset_univ W, by
  unfold claim2; intro V E G hG W H _ x hx y hy h; subst h; exact ⟨fun ⟨e, he⟩ => ⟨e, he.1⟩, fun ⟨e, he⟩ => ⟨e, he, hx, hy⟩⟩⟩

end GapBaseJC3.Proofs
