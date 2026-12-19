import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Interpreting first order languages.
Regenerate the pin with

    lake exe leanify prepare tests/GapFirstOrderInterpretationCarriers/article.tex --lean tests/GapFirstOrderInterpretationCarriers/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFirstOrderInterpretationCarriers.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFirstOrderInterpretationCarriers "article.tex" "fnv1a64:7e6490db38925d95" with GapFirstOrderInterpretationCarriers.vocabulary
