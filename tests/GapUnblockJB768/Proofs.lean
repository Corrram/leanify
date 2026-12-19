import GapUnblockJB768.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB768.Proofs
open GapUnblockJB768 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.p
  let _ := z.t
  exact Alexandrov.self_mem_principalOpen z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.p
  let _ := z.t
  exact Alexandrov.isSheaf_principalsKanExtension (X := z.X) z.F⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.P.toFiniteQuotientFunctor.map_id z.U⟩

end GapUnblockJB768.Proofs
