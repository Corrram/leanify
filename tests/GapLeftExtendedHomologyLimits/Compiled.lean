import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Universal maps for extended complexes.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtendedHomologyLimits/article.tex --lean tests/GapLeftExtendedHomologyLimits/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtendedHomologyLimits.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtendedHomologyLimits "article.tex" "fnv1a64:a2d5042b1f7c93ce" with GapLeftExtendedHomologyLimits.vocabulary
