import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Consequences of an internal equivalence relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapInternalRelationPairs/article.tex --lean tests/GapInternalRelationPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInternalRelationPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInternalRelationPairs "article.tex" "fnv1a64:7575a62381442fd4" with GapInternalRelationPairs.vocabulary
