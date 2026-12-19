import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Free rings on commutative monoids.
Regenerate the pin with

    lake exe leanify prepare tests/GapFreeMonoidAlgebras/article.tex --lean tests/GapFreeMonoidAlgebras/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFreeMonoidAlgebras.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFreeMonoidAlgebras "article.tex" "fnv1a64:5b8167972f71d861" with GapFreeMonoidAlgebras.vocabulary
