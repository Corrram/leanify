import GapUnblockJB172.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB172.Proofs
open GapUnblockJB172 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact fun U => map_zero (CategoryTheory.ConcreteCategory.hom (f.2.2.2.app U))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro s
  exact fun _ _ f => s.2.2.2 f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E
  exact TopCat.Presheaf.EtaleSpace.continuous_base E.2⟩

end GapUnblockJB172.Proofs
