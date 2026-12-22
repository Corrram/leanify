import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ideal maps and quotient congruences.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealFunctorLaws/article.tex --lean tests/GapIdealFunctorLaws/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealFunctorLaws.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealFunctorLaws "article.tex" "fnv1a64:e6f6d5df8042f552" with GapIdealFunctorLaws.vocabulary
