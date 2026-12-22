import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of a formal coproduct isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductIsoComponents/article.tex --lean tests/GapFormalCoproductIsoComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductIsoComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductIsoComponents "article.tex" "fnv1a64:2e320e3db8b254d5" with GapFormalCoproductIsoComponents.vocabulary
