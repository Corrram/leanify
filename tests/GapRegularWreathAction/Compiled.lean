import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action and projection of the regular wreath product.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularWreathAction/article.tex --lean tests/GapRegularWreathAction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularWreathAction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularWreathAction "article.tex" "fnv1a64:f0fda4b651ca0ca6" with GapRegularWreathAction.vocabulary
