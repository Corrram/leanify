import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The base two cell of a morphism between enriched arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedOrdinaryCell/article.tex --lean tests/GapEnrichedOrdinaryCell/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedOrdinaryCell.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedOrdinaryCell "article.tex" "fnv1a64:28c727c0f5cddacc" with GapEnrichedOrdinaryCell.vocabulary
