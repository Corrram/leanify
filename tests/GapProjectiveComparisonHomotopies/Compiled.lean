import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projective comparison homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveComparisonHomotopies/article.tex --lean tests/GapProjectiveComparisonHomotopies/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveComparisonHomotopies.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveComparisonHomotopies "article.tex" "fnv1a64:71e23696686321aa" with GapProjectiveComparisonHomotopies.vocabulary
