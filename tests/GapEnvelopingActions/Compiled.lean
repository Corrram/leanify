import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Enveloping algebra actions on rings and matrices.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnvelopingActions/article.tex --lean tests/GapEnvelopingActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnvelopingActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnvelopingActions "article.tex" "fnv1a64:e05720f51a224471" with GapEnvelopingActions.vocabulary
