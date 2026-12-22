import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring embeddings through splitting subextensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSplittingFieldFactors/article.tex --lean tests/GapSplittingFieldFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSplittingFieldFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSplittingFieldFactors "article.tex" "fnv1a64:f812f0a80f45d6db" with GapSplittingFieldFactors.vocabulary
