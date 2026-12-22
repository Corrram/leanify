import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): partial functions and computability relative to an oracle.
Regenerate the pin with

    lake exe leanify prepare tests/GapPFunJC1/article.tex --lean tests/GapPFunJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPFunJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPFunJC1 "article.tex" "fnv1a64:277e574fdbf03f16" with GapPFunJC1.vocabulary
