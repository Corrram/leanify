import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Evaluating the cochains of a formal simplicial object.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductCochainValues/article.tex --lean tests/GapFormalCoproductCochainValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductCochainValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductCochainValues "article.tex" "fnv1a64:aa4d968b1b434a90" with GapFormalCoproductCochainValues.vocabulary
