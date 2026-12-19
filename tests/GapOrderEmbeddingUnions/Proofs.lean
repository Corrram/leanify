import GapOrderEmbeddingUnions.Article

namespace GapOrderEmbeddingUnions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact PartOrdEmb.orderIsoEquivIso.symm_apply_apply f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,P⟩
  intro d b h c j
  exact (PartOrdEmb.isColimitOfPredicateSet P h).fac c j⟩

end GapOrderEmbeddingUnions.Proofs
