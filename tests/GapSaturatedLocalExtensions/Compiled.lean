import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization of saturated submodules.
Regenerate the pin with

    lake exe leanify prepare tests/GapSaturatedLocalExtensions/article.tex --lean tests/GapSaturatedLocalExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSaturatedLocalExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSaturatedLocalExtensions "article.tex" "fnv1a64:c5e519fcb180b25d" with GapSaturatedLocalExtensions.vocabulary
