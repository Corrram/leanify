import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing product diagrams.
Regenerate the pin with

    lake exe leanify prepare tests/GapFanProductFactorizations/article.tex --lean tests/GapFanProductFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFanProductFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFanProductFactorizations "article.tex" "fnv1a64:37ec858c7c83ea52" with GapFanProductFactorizations.vocabulary
