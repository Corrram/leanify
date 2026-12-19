import GapUnblockJB1049.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1049.Proofs
open GapUnblockJB1049 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hA
  exact (z.f.compStruct z.g).comp_unique z.s .refl .refl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hA
  exact ((z.f.compStruct z.g).comp_unique z.s .refl .refl).homotopicR⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hA
  exact SSet.Truncated.homotopicL_iff_homotopicR⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.hA
  exact (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac z.s.homotopyCategory₂_fac).d₁⟩

end GapUnblockJB1049.Proofs
