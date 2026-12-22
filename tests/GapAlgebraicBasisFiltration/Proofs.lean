import GapAlgebraicBasisFiltration.Article

namespace GapAlgebraicBasisFiltration.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro F _ E _ _ d
  let := d.inf; let := d.alg; exact Field.Emb.Cardinal.adjoin_image_leastExt (F := F) (E := E) d.i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro F _ E _ _ d
  let := d.inf; let := d.alg; exact Field.Emb.Cardinal.filtration_succ (F := F) (E := E) d.i⟩

end GapAlgebraicBasisFiltration.Proofs
