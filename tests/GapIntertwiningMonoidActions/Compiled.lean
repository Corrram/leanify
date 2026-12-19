import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending linearity.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntertwiningMonoidActions/article.tex --lean tests/GapIntertwiningMonoidActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntertwiningMonoidActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntertwiningMonoidActions "article.tex" "fnv1a64:fc6505ac784806aa" with GapIntertwiningMonoidActions.vocabulary
