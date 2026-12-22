import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Localization of projective sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapProjectiveGermEvaluation/article.tex --lean tests/GapProjectiveGermEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProjectiveGermEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProjectiveGermEvaluation "article.tex" "fnv1a64:881d553d2bf55cf3" with GapProjectiveGermEvaluation.vocabulary
