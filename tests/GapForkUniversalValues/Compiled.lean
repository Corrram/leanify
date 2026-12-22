import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The universal correspondence of a fork.
Regenerate the pin with

    lake exe leanify prepare tests/GapForkUniversalValues/article.tex --lean tests/GapForkUniversalValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapForkUniversalValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapForkUniversalValues "article.tex" "fnv1a64:8d339358036d65ab" with GapForkUniversalValues.vocabulary
