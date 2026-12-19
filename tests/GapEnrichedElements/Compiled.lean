import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordinary arrows and enriched hom objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichedElements/article.tex --lean tests/GapEnrichedElements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichedElements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichedElements "article.tex" "fnv1a64:faa919e9186e367a" with GapEnrichedElements.vocabulary
