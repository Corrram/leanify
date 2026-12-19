import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Underlying maps of algebra morphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapComposedAlgebraMorphisms/article.tex --lean tests/GapComposedAlgebraMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComposedAlgebraMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComposedAlgebraMorphisms "article.tex" "fnv1a64:3abf92e53ea1ec8b" with GapComposedAlgebraMorphisms.vocabulary
