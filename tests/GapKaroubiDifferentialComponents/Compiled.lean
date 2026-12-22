import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials in the degreewise Karoubi completion.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiDifferentialComponents/article.tex --lean tests/GapKaroubiDifferentialComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiDifferentialComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiDifferentialComponents "article.tex" "fnv1a64:267f1610bd01f71d" with GapKaroubiDifferentialComponents.vocabulary
