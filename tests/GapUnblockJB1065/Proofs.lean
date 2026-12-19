import GapUnblockJB1065.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1065.Proofs
open GapUnblockJB1065 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hC
  exact (TopCat.Sheaf.restrictHomEquivHom z.F z.G z.basis).apply_symm_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.hC
  exact ⟨TopCat.Sheaf.isTerminalOfEmpty z.G⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.hC
  exact ⟨TopCat.Sheaf.isTerminalOfEqEmpty z.G z.empty⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  let _ := z.hC
  let g : (TopCat.of (z.B z.i)).Sheaf z.C := ((z.B z.i).sheafRestrict (C := z.C)).obj z.G
  exact ⟨TopCat.Sheaf.isTerminalOfEmpty g⟩⟩

end GapUnblockJB1065.Proofs
