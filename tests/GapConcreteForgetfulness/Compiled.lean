import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Faithfulness over sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapConcreteForgetfulness/article.tex --lean tests/GapConcreteForgetfulness/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapConcreteForgetfulness.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapConcreteForgetfulness "article.tex" "fnv1a64:7eccd533b4c93d18" with GapConcreteForgetfulness.vocabulary
