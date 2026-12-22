import GapDeviceVA5.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA5.Proofs
open GapDeviceVA5 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ L _ _ M _ _ _ N _ _ _ f ⟨ψ, e⟩; subst e; exact map_zero ψ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V W G H f ⟨ψ, e⟩; exact ⟨ψ.toHom, e⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V W G H f ⟨ψ, e⟩; subst e; exact ψ.injective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V W G H f r s x y ⟨ψ, e⟩ h; subst e; exact ψ.map_rel h⟩

end GapDeviceVA5.Proofs
