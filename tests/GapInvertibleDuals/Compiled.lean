import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluation and duality.
Regenerate the pin with

    lake exe leanify prepare tests/GapInvertibleDuals/article.tex --lean tests/GapInvertibleDuals/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInvertibleDuals.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInvertibleDuals "article.tex" "fnv1a64:b87ee7ae544980c2" with GapInvertibleDuals.vocabulary
