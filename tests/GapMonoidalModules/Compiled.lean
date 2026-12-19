import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unit laws for modules over monoid objects.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidalModules/article.tex --lean tests/GapMonoidalModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidalModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidalModules "article.tex" "fnv1a64:638148f760f1e946" with GapMonoidalModules.vocabulary
