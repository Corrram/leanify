import GapUnblockJB1393.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1393.Proofs
open GapUnblockJB1393 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  exact map_mul (spectralMulAlgNorm z.K z.L) z.x z.y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  exact fun h => seminormFromConst_apply_c (f := (spectralAlgNorm z.K z.L).toRingNorm.toRingSeminorm) (c := z.x) h spectralAlgNorm_isPowMul⟩

end GapUnblockJB1393.Proofs
