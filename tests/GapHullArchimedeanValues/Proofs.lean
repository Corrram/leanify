import GapHullArchimedeanValues.Article

namespace GapHullArchimedeanValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ _ _ x
  exact ArchimedeanClass.mk_out x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ _ _ x
  exact (DivisibleHull.archimedeanClassOrderIso G).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ _ _ x
  exact MulArchimedeanClass.mk_out x⟩

end GapHullArchimedeanValues.Proofs
