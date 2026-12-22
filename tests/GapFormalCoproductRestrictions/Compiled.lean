import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restricting from formal coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductRestrictions/article.tex --lean tests/GapFormalCoproductRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductRestrictions "article.tex" "fnv1a64:ce32ae453789eef8" with GapFormalCoproductRestrictions.vocabulary
