import GapUnblockJB418.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB418.Proofs
open GapUnblockJB418 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVComplementOf K)) (p.2.1.isComplEquivProj.symm_apply_apply p.2.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVRetractionOf K)) (p.2.1.isComplEquivProj.apply_symm_apply p.2.2)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ p
  exact congrArg (fun x => (⟨p.1,p.2.1,x⟩ : JBVRetractionOf K)) (p.2.1.isIdempotentElemEquiv.apply_symm_apply p.2.2)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ p
  rcases p with ⟨X, U, f, h, hU⟩
  subst U
  exact (LinearMap.isProj_range_iff_isIdempotentElem f).mpr h⟩

end GapUnblockJB418.Proofs
