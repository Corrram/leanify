import GapSheafClasses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafClasses.Proofs
open GapSheafClasses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  let _ := A.2.1.down
  let _ := A.2.2.1.down
  exact Sheaf.H.map_id_apply A.2.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC h A
  exact ⟨A.property.mono_f, A.property.epi_g⟩⟩

end GapSheafClasses.Proofs
