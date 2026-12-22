import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating Lie derivations.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedLieDerivations/article.tex --lean tests/GapMarkedLieDerivations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedLieDerivations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedLieDerivations "article.tex" "fnv1a64:b3b4f2d95be34162" with GapMarkedLieDerivations.vocabulary
