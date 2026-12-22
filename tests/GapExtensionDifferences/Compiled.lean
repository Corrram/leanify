import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Differences of extension morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapExtensionDifferences/article.tex --lean tests/GapExtensionDifferences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapExtensionDifferences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapExtensionDifferences "article.tex" "fnv1a64:6343cbd45ad7115f" with GapExtensionDifferences.vocabulary
