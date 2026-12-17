import GapUnblockJB65.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB65.Proofs
open GapUnblockJB65 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ Y _ f ⟨e, rfl⟩
  exact e.toFun.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ Y _ f g H A hA ⟨hf, hg⟩
  have he : A = H.2.2.1 := Set.ext hA
  subst A
  exact ⟨H.1, H.2.1, hf, hg, ⟨H.2.2.2⟩⟩⟩

end GapUnblockJB65.Proofs
