import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Affine schemes and their structure maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineSchemeStructureMaps/article.tex --lean tests/GapAffineSchemeStructureMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineSchemeStructureMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineSchemeStructureMaps "article.tex" "fnv1a64:cefa70063b1dac81" with GapAffineSchemeStructureMaps.vocabulary
