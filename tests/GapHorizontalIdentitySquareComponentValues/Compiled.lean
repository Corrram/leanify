import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of the horizontal identity square.
Regenerate the pin with

    lake exe leanify prepare tests/GapHorizontalIdentitySquareComponentValues/article.tex --lean tests/GapHorizontalIdentitySquareComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHorizontalIdentitySquareComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHorizontalIdentitySquareComponentValues "article.tex" "fnv1a64:a310478188939f6d" with GapHorizontalIdentitySquareComponentValues.vocabulary
