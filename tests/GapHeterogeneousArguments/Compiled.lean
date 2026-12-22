import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Separating the first argument of a heterogeneous function.
Regenerate the pin with

    lake exe leanify prepare tests/GapHeterogeneousArguments/article.tex --lean tests/GapHeterogeneousArguments/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHeterogeneousArguments.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHeterogeneousArguments "article.tex" "fnv1a64:2266fe7ca71d7a40" with GapHeterogeneousArguments.vocabulary
