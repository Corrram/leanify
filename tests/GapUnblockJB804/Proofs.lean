import GapUnblockJB804.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB804.Proofs
open GapUnblockJB804 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact LinearPMap.supSpanSingleton_apply_self _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact LinearPMap.domRestrict_le⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact LinearPMap.le_sSup _ z.hm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ _ z
  exact LinearPMap.inverse_range z.hf⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro E _ _ z
  exact LinearPMap.eqLocus_zero.trans z.hf⟩

end GapUnblockJB804.Proofs
