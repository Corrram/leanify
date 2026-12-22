import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transformations of lax functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapLaxTransformations/article.tex --lean tests/GapLaxTransformations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLaxTransformations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLaxTransformations "article.tex" "fnv1a64:780c1e55b7eb46bc" with GapLaxTransformations.vocabulary
