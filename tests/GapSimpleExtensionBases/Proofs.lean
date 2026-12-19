import GapSimpleExtensionBases.Article

namespace GapSimpleExtensionBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ x
  exact (PowerBasis.equivAdjoinSimple_gen (Leanify.Types.PrimitiveFieldBasis x)).trans (by exact PowerBasis.ofAdjoinSimpleEqTop_gen x.property.1 x.property.2.1)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ x
  exact (PowerBasis.equivAdjoinSimple_gen (Leanify.Types.PrimitiveAlgebraBasis x)).trans (by exact PowerBasis.ofAdjoinEqTop'_gen x.property.1 x.property.2.2)⟩

end GapSimpleExtensionBases.Proofs
