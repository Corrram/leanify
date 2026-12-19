import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal maps for extended complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightExtendedHomologyLimits/article.tex --lean tests/GapRightExtendedHomologyLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightExtendedHomologyLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightExtendedHomologyLimits "article.tex" "fnv1a64:f9bcbd1844e9fd74" with GapRightExtendedHomologyLimits.vocabulary
