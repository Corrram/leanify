import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bijections and isomorphisms of sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapBijectionValues/article.tex --lean tests/GapBijectionValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBijectionValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBijectionValues "article.tex" "fnv1a64:67b1a82e2384beb3" with GapBijectionValues.vocabulary
