import GapUnblockJB936.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB936.Proofs
open GapUnblockJB936 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact z.A.extend_coe z.hw _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact z.A.compare_coe z.B _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact z.B.compare_coe z.A _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ z
  exact z.A.map_coe z.B z.e.uniformContinuous _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X _ z
  exact z.A.mapEquiv_coe z.B z.e _⟩

end GapUnblockJB936.Proofs
