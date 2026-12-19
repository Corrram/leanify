import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Endpoint values in natural number recursions.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntervalRecursion/article.tex --lean tests/GapIntervalRecursion/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntervalRecursion.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntervalRecursion "article.tex" "fnv1a64:8848219697078ee9" with GapIntervalRecursion.vocabulary
