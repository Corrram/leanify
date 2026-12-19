import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recognizing bases of powers.
Regenerate the pin with

    lake exe leanify prepare tests/GapPowerBasisRecognition/article.tex --lean tests/GapPowerBasisRecognition/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPowerBasisRecognition.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPowerBasisRecognition "article.tex" "fnv1a64:24e42109e9e34c92" with GapPowerBasisRecognition.vocabulary
