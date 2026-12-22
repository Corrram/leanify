import GapUnblockJB1018.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1018.Proofs
open GapUnblockJB1018 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (DFunLike.congr_fun (LinearAlgebra.FreeProduct.lift_comp_ι (i := z.i) z.R (fun j => z.A j) z.F) z.a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact LinearAlgebra.FreeProduct.lift_comp_ι _ _ z.F⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact LinearAlgebra.FreeProduct.lift_algebraMap _ _ z.F _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact map_one _⟩

end GapUnblockJB1018.Proofs
