import GapUnblockJB270.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB270.Proofs
open GapUnblockJB270 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f
  exact f.toEquiv.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ f a
  ext b
  constructor
  · rintro ⟨c, h, rfl⟩
    exact f.toOrderHom.monotone h
  · intro h
    exact f.exists_map_eq_of_map_le' h⟩

end GapUnblockJB270.Proofs
