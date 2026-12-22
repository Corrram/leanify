import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The target of an edge in a simplicial path is the next vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapPathTargetAgreement/article.tex --lean tests/GapPathTargetAgreement/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPathTargetAgreement.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPathTargetAgreement "article.tex" "fnv1a64:abe07a6f4187ef37" with GapPathTargetAgreement.vocabulary
