import GapUnblockJB712.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB712.Proofs
open GapUnblockJB712 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z i
  exact Pi.basis_apply (Ms := fun _ : Fin z.n => z.M) (ιs := fun _ => Fin z.k) z.b ⟨i,z.p i⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  exact Basis.multilinearMap_apply_apply (M := fun _ : Fin z.n => z.M) (κ := fun _ => Fin z.k) z.b z.c (z.p,z.j) z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ z
  classical
  exact MultilinearMap.freeFinsuppEquiv_single (κ := fun _ : Fin z.n => Fin z.k) (z.p,z.j) z.r (fun i => (z.b i).repr (z.x i))⟩

end GapUnblockJB712.Proofs
