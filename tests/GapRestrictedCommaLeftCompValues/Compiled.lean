import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The left component of a restricted comma composition comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedCommaLeftCompValues/article.tex --lean tests/GapRestrictedCommaLeftCompValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedCommaLeftCompValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedCommaLeftCompValues "article.tex" "fnv1a64:6ed2e0c4c2bdd18b" with GapRestrictedCommaLeftCompValues.vocabulary
