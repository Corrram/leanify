import GapUnblockJB903.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB903.Proofs
open GapUnblockJB903 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact z.s.isType₂_δ.strictMono_φ rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact SSet.prodStdSimplex.pairingCore.IsType₂.φ_succ_snd z.s.δ rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact SSet.prodStdSimplex.type₁_pairingCore _ z.s⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact SSet.prodStdSimplex.pairing_castSucc z.k z.n⟩

end GapUnblockJB903.Proofs
