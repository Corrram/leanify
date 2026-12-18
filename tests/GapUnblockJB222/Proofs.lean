import GapUnblockJB222.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB222.Proofs
open GapUnblockJB222 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro t
  let := t.q
  exact congrArg (fun x => (⟨t.n,t.F,t.X,x⟩ : JBManyFixOf)) (MvQPF.Fix.mk_dest t.x)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro t
  let := t.q
  exact congrArg (fun x => (⟨t.n,t.F,t.X,x⟩ : JBManyFixLayerOf)) (MvQPF.Fix.dest_mk t.x)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro t
  let := t.q
  exact congrArg (fun x => (⟨t.n,t.F,t.X,x⟩ : JBManyCofixOf)) (MvQPF.Cofix.mk_dest t.x)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro t
  let := t.q
  exact congrArg (fun x => (⟨t.n,t.F,t.X,x⟩ : JBManyCofixLayerOf)) (MvQPF.Cofix.dest_mk t.x)⟩

end GapUnblockJB222.Proofs
