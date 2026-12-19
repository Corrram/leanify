import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators and relations for differentials.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaehlerPresentations/article.tex --lean tests/GapKaehlerPresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaehlerPresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaehlerPresentations "article.tex" "fnv1a64:1eef6d69f381aa22" with GapKaehlerPresentations.vocabulary
