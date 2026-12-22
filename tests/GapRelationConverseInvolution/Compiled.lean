import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The relation recovered by taking converses twice.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelationConverseInvolution/article.tex --lean tests/GapRelationConverseInvolution/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelationConverseInvolution.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelationConverseInvolution "article.tex" "fnv1a64:da260e4d5e424cab" with GapRelationConverseInvolution.vocabulary
