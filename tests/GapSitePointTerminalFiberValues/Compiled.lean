import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The fiber of a terminal object at a point.
Regenerate the pin with

    lake exe leanify prepare tests/GapSitePointTerminalFiberValues/article.tex --lean tests/GapSitePointTerminalFiberValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSitePointTerminalFiberValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSitePointTerminalFiberValues "article.tex" "fnv1a64:c38d401480b1e54e" with GapSitePointTerminalFiberValues.vocabulary
