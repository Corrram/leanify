import GapDeviceVA11.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA11.Proofs
open GapDeviceVA11 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro k _ G _ V _ _ W _ _ r s f ⟨ρ, σ, ψ, _, _, h⟩
  obtain rfl : (⇑ψ.toLinearMap) = f := funext h
  exact ψ.toLinearMap.isLinear⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro k _ G _ V _ _ W _ _ r s f g v ⟨ρ, σ, ψ, hr, hs, h⟩
  rw [← hr, ← hs, ← h, ← h]; exact LinearMap.congr_fun (ψ.isIntertwining' g) v⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro M _ _ _ N _ _ _ f _ ⟨e, h⟩; exact ⟨e.toOrderEmbedding, h⟩⟩

end GapDeviceVA11.Proofs
