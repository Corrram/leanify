import GapUnblockJB1091.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1091.Proofs
open GapUnblockJB1091 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨fun h => ⟨⟨Opens.pointGrothendieckTopologyHomEquiv.symm h⟩, Opens.pointGrothendieckTopologyHomEquiv.injective⟩, fun ⟨⟨f⟩,_⟩ => Opens.pointGrothendieckTopologyHomEquiv f⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  infer_instance⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology E⟩

end GapUnblockJB1091.Proofs
