import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inclusions of substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubstructureInclusions/article.tex --lean tests/GapSubstructureInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubstructureInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubstructureInclusions "article.tex" "fnv1a64:dffb56e7bbfd7429" with GapSubstructureInclusions.vocabulary
