import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inertia and coideals.
Regenerate the pin with

    lake exe leanify prepare tests/GapInertiaAndCoideals/article.tex --lean tests/GapInertiaAndCoideals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInertiaAndCoideals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInertiaAndCoideals "article.tex" "fnv1a64:af5f57074dd3a9bb" with GapInertiaAndCoideals.vocabulary
