import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections of isomorphic sheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapCondensedValues/article.tex --lean tests/GapCondensedValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCondensedValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCondensedValues "article.tex" "fnv1a64:3f74141b58414f5d" with GapCondensedValues.vocabulary
