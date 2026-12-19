import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Marked configurations in a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapMarkedActionConfigurations/article.tex --lean tests/GapMarkedActionConfigurations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMarkedActionConfigurations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMarkedActionConfigurations "article.tex" "fnv1a64:9e2ed8609721b531" with GapMarkedActionConfigurations.vocabulary
