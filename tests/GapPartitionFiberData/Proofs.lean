import GapPartitionFiberData.Article

namespace GapPartitionFiberData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X A
  exact (Function.Fiber.mem_iff_eq_image _ _ _).mpr (Function.Fiber.map_preimage_eq_image _ _)⟩

end GapPartitionFiberData.Proofs
