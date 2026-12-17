import GapUnblockJB44.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB44.Proofs
open GapUnblockJB44 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ p _ q _ H ⟨hg, hh⟩
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, hg, hh, ⟨H.2.2.2.2⟩⟩⟩

theorem proof1 : obligation1 := ⟨by unfold meaningful1; intros; assumption, by
  unfold claim1; intro X _ p _ q _ A hA hq
  obtain ⟨x, y, a, b, ha, hb, e⟩ := (hA q).mp hq
  exact ⟨x, y, a, b, ha, hb, Path.Homotopic.Quotient.exact e⟩⟩

end GapUnblockJB44.Proofs
