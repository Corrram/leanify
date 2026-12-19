import GapUnblockJB921.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB921.Proofs
open GapUnblockJB921 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.t
  exact Path.Homotopic.projLeft_prod _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.t
  exact Path.Homotopic.projRight_prod _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.t
  exact Path.Homotopic.prod_projLeft_projRight _⟩

end GapUnblockJB921.Proofs
