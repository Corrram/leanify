import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC2): restrictions and ranges of partial maps, continuity, Turing reducibility.
Regenerate the pin with

    lake exe leanify prepare tests/GapPartialJC1/article.tex --lean tests/GapPartialJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPartialJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPartialJC1 "article.tex" "fnv1a64:ab5c2121296b14a3" with GapPartialJC1.vocabulary
