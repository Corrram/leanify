import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Algebraic closures over integral domains.
Regenerate the pin with

    lake exe leanify prepare tests/GapDomainClosureComparison/article.tex --lean tests/GapDomainClosureComparison/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDomainClosureComparison.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDomainClosureComparison "article.tex" "fnv1a64:15bb32392f401bfa" with GapDomainClosureComparison.vocabulary
