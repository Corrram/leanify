import GapUnblockJB1547.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1547.Proofs
open GapUnblockJB1547 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  exact map_one (ProfiniteGrp.Hom.hom z.f)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  exact map_mul (ProfiniteGrp.Hom.hom z.f) _ _⟩

end GapUnblockJB1547.Proofs
