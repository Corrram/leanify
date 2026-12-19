import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The components of precomposition of a dinatural transformation.
Regenerate the pin with

    lake exe leanify prepare tests/GapDinaturalPreComponentValues/article.tex --lean tests/GapDinaturalPreComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDinaturalPreComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDinaturalPreComponentValues "article.tex" "fnv1a64:5e95f5371f16ea3f" with GapDinaturalPreComponentValues.vocabulary
