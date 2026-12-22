import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal coproduct cofans.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductCofans/article.tex --lean tests/GapFormalCoproductCofans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductCofans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductCofans "article.tex" "fnv1a64:cf916ea76ab1f0b3" with GapFormalCoproductCofans.vocabulary
