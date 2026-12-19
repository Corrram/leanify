import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Domains of Diophantine partial functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiophantineDomains/article.tex --lean tests/GapDiophantineDomains/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiophantineDomains.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiophantineDomains "article.tex" "fnv1a64:c7794b3405331e9d" with GapDiophantineDomains.vocabulary
