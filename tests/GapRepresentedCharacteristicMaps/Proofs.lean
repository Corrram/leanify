import GapRepresentedCharacteristicMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRepresentedCharacteristicMaps.Proofs
open GapRepresentedCharacteristicMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a
  let := S.b
  exact S.h.homEquiv.apply_symm_apply (Subobject.mk S.m)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC S
  let := S.a
  let := S.b
  exact S.h.pullback_homEquiv_symm_obj_Ω₀ (Subobject.mk S.m)⟩

end GapRepresentedCharacteristicMaps.Proofs
