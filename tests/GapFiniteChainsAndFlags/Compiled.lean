import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lexicographic chains and flags.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteChainsAndFlags/article.tex --lean tests/GapFiniteChainsAndFlags/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteChainsAndFlags.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteChainsAndFlags "article.tex" "fnv1a64:38e2abcc724f583b" with GapFiniteChainsAndFlags.vocabulary
