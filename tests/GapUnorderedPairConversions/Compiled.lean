import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Describing unordered pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnorderedPairConversions/article.tex --lean tests/GapUnorderedPairConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnorderedPairConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnorderedPairConversions "article.tex" "fnv1a64:f348be4048f52cf1" with GapUnorderedPairConversions.vocabulary
