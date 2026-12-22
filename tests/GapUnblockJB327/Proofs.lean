import GapUnblockJB327.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB327.Proofs
open GapUnblockJB327 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ L
  let := L.1.field
  let := L.1.alg
  exact ⟨0,L.2.toIntermediateField.zero_mem⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ C
  let := C.1.field
  let := C.1.alg
  obtain ⟨x,h⟩ := Quotient.exists_rep C.2
  exact ⟨x,ConjRootClass.mem_carrier.mpr h⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X C
  let := C.1.group
  let := C.1.act
  obtain ⟨x,h⟩ := Quotient.exists_rep C.2
  exact ⟨x,MulAction.orbitRel.Quotient.mem_orbit.mpr h⟩⟩

end GapUnblockJB327.Proofs
