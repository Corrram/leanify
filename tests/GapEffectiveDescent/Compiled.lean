import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Descent along effective epimorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapEffectiveDescent/article.tex --lean tests/GapEffectiveDescent/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEffectiveDescent.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEffectiveDescent "article.tex" "fnv1a64:5320be4995c5476a" with GapEffectiveDescent.vocabulary
