import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and affine opens.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineOpenIdentifications/article.tex --lean tests/GapAffineOpenIdentifications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineOpenIdentifications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineOpenIdentifications "article.tex" "fnv1a64:4b661a5b84378084" with GapAffineOpenIdentifications.vocabulary
