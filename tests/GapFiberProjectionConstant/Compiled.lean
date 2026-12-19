import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The composite of the chosen fiber inclusion with the projection is constant.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberProjectionConstant/article.tex --lean tests/GapFiberProjectionConstant/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberProjectionConstant.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberProjectionConstant "article.tex" "fnv1a64:e3e721330ec2c378" with GapFiberProjectionConstant.vocabulary
