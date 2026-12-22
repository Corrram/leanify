import GapUnblockJB1713.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1713.Proofs
open GapUnblockJB1713 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  exact HomotopicalAlgebra.BifibrantObject.HoCat.homEquivLeft.symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.cat
  let _ := z.mc
  let _ := z.cx
  let _ := z.cy
  let _ := z.fx
  let _ := z.fy
  exact HomotopicalAlgebra.BifibrantObject.HoCat.homEquivRight.symm_apply_apply _⟩

end GapUnblockJB1713.Proofs
