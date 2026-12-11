import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normed spaces over a nontrivially normed field and the differentiable and analytic maps between them, from Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapCalculus/article.tex --lean tests/GapCalculus/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCalculus.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCalculus "article.tex" "fnv1a64:7347fed06f1254ba" with GapCalculus.vocabulary
