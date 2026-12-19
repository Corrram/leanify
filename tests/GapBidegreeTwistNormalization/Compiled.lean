import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The twist on a single coordinate axis is trivial.
Regenerate the pin with

    lake exe leanify prepare tests/GapBidegreeTwistNormalization/article.tex --lean tests/GapBidegreeTwistNormalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBidegreeTwistNormalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBidegreeTwistNormalization "article.tex" "fnv1a64:9feae9b0df6b9797" with GapBidegreeTwistNormalization.vocabulary
