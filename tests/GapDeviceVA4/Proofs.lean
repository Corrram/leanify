import GapDeviceVA4.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA4.Proofs
open GapDeviceVA4 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ C _ _ _ D _ _ _ f ⟨ψ, e⟩; subst e; exact map_zero ψ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ A _ _ B _ _ f ⟨ψ, e⟩; exact ⟨(ψ : A →ₐ[R] B), e⟩⟩

end GapDeviceVA4.Proofs
