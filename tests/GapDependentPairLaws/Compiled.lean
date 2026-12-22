import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rearranging indexed pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentPairLaws/article.tex --lean tests/GapDependentPairLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentPairLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentPairLaws "article.tex" "fnv1a64:dbc0c712f0a2123a" with GapDependentPairLaws.vocabulary
