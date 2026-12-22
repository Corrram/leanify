import GapUnblockJB1143.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1143.Proofs
open GapUnblockJB1143 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact (Path.Homotopy.concatSubpath z.f z.p).map_zero_left z.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (Path.Homotopy.concatSubpath z.f z.p).map_one_left z.u⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ z
  exact (Path.Homotopy.concat (z.f ∘ z.p) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ)) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ)) (fun k ↦ Path.Homotopy.refl (z.f.subpath (z.p k.castSucc) (z.p k.succ)))).map_one_left z.u⟩

end GapUnblockJB1143.Proofs
