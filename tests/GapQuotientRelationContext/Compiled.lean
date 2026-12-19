import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Invariance of the quotient arrow under substitution between fixed factors.
Regenerate the pin with

    lake exe leanify prepare tests/GapQuotientRelationContext/article.tex --lean tests/GapQuotientRelationContext/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapQuotientRelationContext.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapQuotientRelationContext "article.tex" "fnv1a64:35dd18c76b7331b2" with GapQuotientRelationContext.vocabulary
