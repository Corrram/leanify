import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Covers from module presentations.
Regenerate the pin with

    lake exe leanify prepare tests/GapModulePresentationCovers/article.tex --lean tests/GapModulePresentationCovers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModulePresentationCovers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModulePresentationCovers "article.tex" "fnv1a64:ef42638431a3384c" with GapModulePresentationCovers.vocabulary
