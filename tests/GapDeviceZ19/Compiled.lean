import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Category theory rows of the ledger (wave 2 of full Mathlib support, 2026-12-09) retried with the natural transformations and the limits of batch U: the precomposition and postcomposition of a natural transformation with a functor, the unitors of a functor, the chosen limit and colimit objects of a functor and the morphisms between them, and properties of a functor (preserving cofiltered limits, pullbacks of coproduct inclusions).
Regenerate the pin with

    lake exe leanify prepare tests/GapDeviceZ19/article.tex --lean tests/GapDeviceZ19/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDeviceZ19.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDeviceZ19 "article.tex" "fnv1a64:e1060f9f046da6ab" with GapDeviceZ19.vocabulary
