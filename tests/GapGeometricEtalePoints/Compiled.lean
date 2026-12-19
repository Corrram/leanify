import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Geometric points of etale sites.
Regenerate the pin with

    lake exe leanify prepare tests/GapGeometricEtalePoints/article.tex --lean tests/GapGeometricEtalePoints/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGeometricEtalePoints.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGeometricEtalePoints "article.tex" "fnv1a64:29b4622c055ca6a3" with GapGeometricEtalePoints.vocabulary
