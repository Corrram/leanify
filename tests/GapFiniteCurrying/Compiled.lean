import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Currying families of finite arity.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteCurrying/article.tex --lean tests/GapFiniteCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteCurrying "article.tex" "fnv1a64:78179954d7127d1a" with GapFiniteCurrying.vocabulary
