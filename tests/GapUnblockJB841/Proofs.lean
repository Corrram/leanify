import GapUnblockJB841.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB841.Proofs
open GapUnblockJB841 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact SSet.horn₃₁.ι₀_desc z.f₀ z.f₂ z.f₃ z.a z.b z.c⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.horn₃₁.ι₂_desc z.f₀ z.f₂ z.f₃ z.a z.b z.c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact SSet.horn₃₁.ι₃_desc z.f₀ z.f₂ z.f₃ z.a z.b z.c⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact SSet.horn₃₂.ι₀_desc z.f₀ z.f₁ z.f₃ z.d z.a z.e⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact SSet.horn₃₂.ι₁_desc z.f₀ z.f₁ z.f₃ z.d z.a z.e⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro z
  exact SSet.horn₃₂.ι₃_desc z.f₀ z.f₁ z.f₃ z.d z.a z.e⟩

end GapUnblockJB841.Proofs
