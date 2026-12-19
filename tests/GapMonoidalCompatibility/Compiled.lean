import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatibility of adjunctions with tensor products.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalCompatibility/article.tex --lean tests/GapMonoidalCompatibility/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalCompatibility.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalCompatibility "article.tex" "fnv1a64:3ef7a7839e489a4f" with GapMonoidalCompatibility.vocabulary
