import GapUnblockJB209.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB209.Proofs
open GapUnblockJB209 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  let := p.cat
  exact fun i => ((TopCat.coneOfConeForget p.c).π.app i).hom.continuous.continuousAt⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  let := p.cat
  exact fun i => ((TopCat.coconeOfCoconeForget p.c).ι.app i).hom.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro s
  exact CategoryTheory.leOfHom s.2.2.2.2.2.2.hom.1.unop⟩

end GapUnblockJB209.Proofs
