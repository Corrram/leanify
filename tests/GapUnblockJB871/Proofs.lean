import GapUnblockJB871.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB871.Proofs
open GapUnblockJB871 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.pb
  exact CompHausLike.pullback.condition _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.pb
  exact CompHausLike.pullback.lift_fst _ _ _ _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.pb
  exact CompHausLike.pullback.lift_snd _ _ _ _ _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  let _ := z.cop
  let _ := z.pb
  exact inferInstanceAs (CompHausLike.HasExplicitPullbacksOfInclusions z.P)⟩

end GapUnblockJB871.Proofs
