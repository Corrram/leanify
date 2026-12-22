import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The commuting square of a morphism in a restricted comma category.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaSquare/article.tex --lean tests/GapRestrictedCommaSquare/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaSquare.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaSquare "article.tex" "fnv1a64:aa1192af733971b4" with GapRestrictedCommaSquare.vocabulary
