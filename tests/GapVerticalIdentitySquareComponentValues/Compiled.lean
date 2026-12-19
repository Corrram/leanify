import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The component of the vertical identity square.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerticalIdentitySquareComponentValues/article.tex --lean tests/GapVerticalIdentitySquareComponentValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerticalIdentitySquareComponentValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerticalIdentitySquareComponentValues "article.tex" "fnv1a64:ce699a4155ebfdaf" with GapVerticalIdentitySquareComponentValues.vocabulary
