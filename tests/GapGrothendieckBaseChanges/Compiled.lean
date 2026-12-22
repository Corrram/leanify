import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Base change for discrete fibers.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckBaseChanges/article.tex --lean tests/GapGrothendieckBaseChanges/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckBaseChanges.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckBaseChanges "article.tex" "fnv1a64:5a2abc5e8b0bdbfa" with GapGrothendieckBaseChanges.vocabulary
