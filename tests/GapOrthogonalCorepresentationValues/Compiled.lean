import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery under the orthogonal reflection correspondence.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrthogonalCorepresentationValues/article.tex --lean tests/GapOrthogonalCorepresentationValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrthogonalCorepresentationValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrthogonalCorepresentationValues "article.tex" "fnv1a64:522e63c446f0fe29" with GapOrthogonalCorepresentationValues.vocabulary
