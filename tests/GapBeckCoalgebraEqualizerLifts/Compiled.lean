import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Identity lift of the Beck coalgebra fork.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckCoalgebraEqualizerLifts/article.tex --lean tests/GapBeckCoalgebraEqualizerLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckCoalgebraEqualizerLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckCoalgebraEqualizerLifts "article.tex" "fnv1a64:4cc1adfdd5fc5773" with GapBeckCoalgebraEqualizerLifts.vocabulary
