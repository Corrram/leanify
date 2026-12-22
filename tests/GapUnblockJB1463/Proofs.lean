import GapUnblockJB1463.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1463.Proofs
open GapUnblockJB1463 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  let _ := (GromovHausdorff.auxGluing z.X z.n).metric
  exact (GromovHausdorff.auxGluing z.X z.n).isom.dist_eq _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  let _ := (GromovHausdorff.auxGluing z.X z.n).metric
  exact (GromovHausdorff.auxGluing z.X z.n).isom.injective⟩

end GapUnblockJB1463.Proofs
