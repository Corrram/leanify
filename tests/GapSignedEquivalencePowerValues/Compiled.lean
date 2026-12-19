import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Negative powers of an equivalence.
Regenerate the pin with

    lake exe leanify prepare tests/GapSignedEquivalencePowerValues/article.tex --lean tests/GapSignedEquivalencePowerValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSignedEquivalencePowerValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSignedEquivalencePowerValues "article.tex" "fnv1a64:3c758d7561cd3b5d" with GapSignedEquivalencePowerValues.vocabulary
