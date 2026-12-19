import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reversing a common refinement of fractions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionRefinements/article.tex --lean tests/GapLeftFractionRefinements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionRefinements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionRefinements "article.tex" "fnv1a64:dcfa0b3e9cb96b12" with GapLeftFractionRefinements.vocabulary
