import GapUnblockJB1392.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1392.Proofs
open GapUnblockJB1392 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  exact congrFun (spectralNorm_eq_invariantExtension z.K z.L).symm z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  exact IsUltrametricDist.algNormOfAlgEquiv_extends z.σ z.k⟩

end GapUnblockJB1392.Proofs
