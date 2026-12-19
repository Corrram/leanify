import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Abelian duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapAbelianArrowUnopUnop/article.tex --lean tests/GapAbelianArrowUnopUnop/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAbelianArrowUnopUnop.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAbelianArrowUnopUnop "article.tex" "fnv1a64:484388faa35498a6" with GapAbelianArrowUnopUnop.vocabulary
