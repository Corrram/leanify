import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Opposite monoid algebras.
Regenerate the pin with

    lake exe leanify prepare tests/GapOppositeMonoidAlgebras/article.tex --lean tests/GapOppositeMonoidAlgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOppositeMonoidAlgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOppositeMonoidAlgebras "article.tex" "fnv1a64:ef2fa946c9cd3253" with GapOppositeMonoidAlgebras.vocabulary
