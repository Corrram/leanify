import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Isomorphisms of fans.
Regenerate the pin with

    lake exe leanify prepare tests/GapFanApexComparisons/article.tex --lean tests/GapFanApexComparisons/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFanApexComparisons.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFanApexComparisons "article.tex" "fnv1a64:6eb4f4502961790e" with GapFanApexComparisons.vocabulary
