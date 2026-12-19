import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two legs of a relation on a pulled back cover.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoverBaseRelationValues/article.tex --lean tests/GapCoverBaseRelationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoverBaseRelationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoverBaseRelationValues "article.tex" "fnv1a64:41f29acf8d96fa37" with GapCoverBaseRelationValues.vocabulary
