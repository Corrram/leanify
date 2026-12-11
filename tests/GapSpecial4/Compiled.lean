import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `complex` and `special` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): The Jacobi theta function of two variables, the beta integral, the partial Gamma function, the hypergeometric function, nested square roots and convergents.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpecial4/article.tex --lean tests/GapSpecial4/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `complex` and `special`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapSpecial4.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["complex", "special"]

#leanify_article GapSpecial4 "article.tex" "fnv1a64:8c53de6efc83005e" with GapSpecial4.vocabulary
