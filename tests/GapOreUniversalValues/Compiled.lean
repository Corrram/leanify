import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Values of universal Ore maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapOreUniversalValues/article.tex --lean tests/GapOreUniversalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOreUniversalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOreUniversalValues "article.tex" "fnv1a64:3ed006ebbef926f5" with GapOreUniversalValues.vocabulary
