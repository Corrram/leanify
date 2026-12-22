import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Naturality of the counit on homological complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiComplexCounitNaturality/article.tex --lean tests/GapKaroubiComplexCounitNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiComplexCounitNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiComplexCounitNaturality "article.tex" "fnv1a64:eb1e2fc1417390ad" with GapKaroubiComplexCounitNaturality.vocabulary
