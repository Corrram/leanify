import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural families of arrows.
Regenerate the pin with

    lake exe leanify prepare tests/GapParametrizedCurrying/article.tex --lean tests/GapParametrizedCurrying/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapParametrizedCurrying.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapParametrizedCurrying "article.tex" "fnv1a64:473f3e960fc425f0" with GapParametrizedCurrying.vocabulary
