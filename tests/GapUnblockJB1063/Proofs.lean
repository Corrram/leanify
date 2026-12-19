import GapUnblockJB1063.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1063.Proofs
open GapUnblockJB1063 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hf
  exact ⟨AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f z.g⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hf
  exact ⟨AlgebraicGeometry.PresheafedSpace.IsOpenImmersion.pullbackConeOfLeftIsLimit z.f.toHom z.g.toHom⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hf
  exact (AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g).condition⟩

end GapUnblockJB1063.Proofs
