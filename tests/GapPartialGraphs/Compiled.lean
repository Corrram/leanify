import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Pairing and iterating partial functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialGraphs/article.tex --lean tests/GapPartialGraphs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialGraphs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialGraphs "article.tex" "fnv1a64:41ff4deb13a1e050" with GapPartialGraphs.vocabulary
