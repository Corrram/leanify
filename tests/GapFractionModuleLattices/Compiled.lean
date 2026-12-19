import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lattices over integral domains.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionModuleLattices/article.tex --lean tests/GapFractionModuleLattices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionModuleLattices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionModuleLattices "article.tex" "fnv1a64:6c3563de70869d92" with GapFractionModuleLattices.vocabulary
