import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free sheaves on affine schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineFreeSheaves/article.tex --lean tests/GapAffineFreeSheaves/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineFreeSheaves.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineFreeSheaves "article.tex" "fnv1a64:528e97d46c113242" with GapAffineFreeSheaves.vocabulary
