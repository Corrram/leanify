import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Representatives and finite selection.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteChoiceRepresentatives/article.tex --lean tests/GapFiniteChoiceRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteChoiceRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteChoiceRepresentatives "article.tex" "fnv1a64:624ca54c8e8b49bd" with GapFiniteChoiceRepresentatives.vocabulary
