import GapDeviceVA3.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes (or about a scheme of Mathlib), so its
statement is Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDeviceVA3.Proofs
open GapDeviceVA3 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ X _ Y _ f g x ⟨ψ, e⟩; subst e; exact ψ.map_smul' g x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro I R _ S _ A B f i x hx ⟨A', B', ψ, hA, hB, e⟩; subst e
  rw [← hB]; exact ψ.map_mem (by rw [← SetLike.mem_coe, hA]; exact hx)⟩

end GapDeviceVA3.Proofs
