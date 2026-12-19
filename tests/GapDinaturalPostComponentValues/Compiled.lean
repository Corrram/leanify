import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The components of postcomposition of a dinatural transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapDinaturalPostComponentValues/article.tex --lean tests/GapDinaturalPostComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDinaturalPostComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDinaturalPostComponentValues "article.tex" "fnv1a64:c372fb4b76afa710" with GapDinaturalPostComponentValues.vocabulary
