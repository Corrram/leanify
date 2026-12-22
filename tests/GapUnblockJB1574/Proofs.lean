import GapUnblockJB1574.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1574.Proofs
open GapUnblockJB1574 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfVAddDisjoint (G := z.G) z.orb z.U z.op z.disj
  exact e.open_source⟩

end GapUnblockJB1574.Proofs
