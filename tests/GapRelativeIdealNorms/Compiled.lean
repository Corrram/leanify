import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicativity of the relative ideal norm.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeIdealNorms/article.tex --lean tests/GapRelativeIdealNorms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeIdealNorms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeIdealNorms "article.tex" "fnv1a64:e0e1254c16c3f197" with GapRelativeIdealNorms.vocabulary
