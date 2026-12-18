import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factoring a relative derivation.
Regenerate the pin with

    lake exe leanify prepare tests/GapUniversalFactors/article.tex --lean tests/GapUniversalFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUniversalFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUniversalFactors "article.tex" "fnv1a64:132c01900bb96f93" with GapUniversalFactors.vocabulary
