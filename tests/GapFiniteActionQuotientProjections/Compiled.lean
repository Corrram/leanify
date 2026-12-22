import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Projecting a coset to a coarser finite quotient.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteActionQuotientProjections/article.tex --lean tests/GapFiniteActionQuotientProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteActionQuotientProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteActionQuotientProjections "article.tex" "fnv1a64:f92cb7be409a78ac" with GapFiniteActionQuotientProjections.vocabulary
