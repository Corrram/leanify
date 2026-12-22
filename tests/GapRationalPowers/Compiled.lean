import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Reduced rational powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapRationalPowers/article.tex --lean tests/GapRationalPowers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRationalPowers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRationalPowers "article.tex" "fnv1a64:6ff3aa946b6b34f8" with GapRationalPowers.vocabulary
