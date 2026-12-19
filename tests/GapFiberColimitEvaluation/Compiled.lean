import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating colimits on the fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberColimitEvaluation/article.tex --lean tests/GapFiberColimitEvaluation/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberColimitEvaluation.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberColimitEvaluation "article.tex" "fnv1a64:b82407bb72cc720a" with GapFiberColimitEvaluation.vocabulary
