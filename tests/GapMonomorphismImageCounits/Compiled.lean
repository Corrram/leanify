import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image comparison for a monomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonomorphismImageCounits/article.tex --lean tests/GapMonomorphismImageCounits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonomorphismImageCounits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonomorphismImageCounits "article.tex" "fnv1a64:f4daba7b8a37d3b7" with GapMonomorphismImageCounits.vocabulary
