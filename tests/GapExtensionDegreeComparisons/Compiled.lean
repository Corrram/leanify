import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differentials of extensions by zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionDegreeComparisons/article.tex --lean tests/GapExtensionDegreeComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionDegreeComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionDegreeComparisons "article.tex" "fnv1a64:f36cbb0d46beb00c" with GapExtensionDegreeComparisons.vocabulary
