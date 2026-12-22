import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Dependent finitely supported functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSparseFibres/article.tex --lean tests/GapSparseFibres/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSparseFibres.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSparseFibres "article.tex" "fnv1a64:4300167451363d0e" with GapSparseFibres.vocabulary
