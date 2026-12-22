import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lie ideals and invariant forms.
Regenerate the pin with

    lake exe leanify prepare tests/GapLieIdealForms/article.tex --lean tests/GapLieIdealForms/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLieIdealForms.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLieIdealForms "article.tex" "fnv1a64:3570d278e8dc1165" with GapLieIdealForms.vocabulary
