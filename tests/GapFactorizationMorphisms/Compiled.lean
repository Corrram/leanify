import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Triangles of factorizations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFactorizationMorphisms/article.tex --lean tests/GapFactorizationMorphisms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFactorizationMorphisms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFactorizationMorphisms "article.tex" "fnv1a64:997f6c4e077047c4" with GapFactorizationMorphisms.vocabulary
