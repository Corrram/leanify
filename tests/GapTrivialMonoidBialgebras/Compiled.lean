import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Trivial monoids and additive notation.
Regenerate the pin with

    lake exe leanify prepare tests/GapTrivialMonoidBialgebras/article.tex --lean tests/GapTrivialMonoidBialgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTrivialMonoidBialgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTrivialMonoidBialgebras "article.tex" "fnv1a64:6151d9261c4ec8c6" with GapTrivialMonoidBialgebras.vocabulary
