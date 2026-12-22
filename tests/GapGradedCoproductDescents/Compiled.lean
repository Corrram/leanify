import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coproducts over degree fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapGradedCoproductDescents/article.tex --lean tests/GapGradedCoproductDescents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGradedCoproductDescents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGradedCoproductDescents "article.tex" "fnv1a64:ddf8fb0ddf6c9dae" with GapGradedCoproductDescents.vocabulary
