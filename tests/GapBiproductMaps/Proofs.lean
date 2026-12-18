import GapBiproductMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBiproductMaps.Proofs
open GapBiproductMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.2.ι_leftRetraction⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.2.2.rightSection_π⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  refine A.2.2.2.1.isBilimit.isLimit.uniq A.2.2.1.bicone.toCone A.2.2.2.2.hom ?_
  rintro ⟨j⟩
  cases j
  · exact A.2.2.2.2.wfst
  · exact A.2.2.2.2.wsnd⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC h A
  exact A.2.2.2.1.isBilimit.isLimit.uniq A.2.2.1.bicone.toCone A.2.2.2.2.hom (fun j => A.2.2.2.2.wπ j.as)⟩

end GapBiproductMaps.Proofs
