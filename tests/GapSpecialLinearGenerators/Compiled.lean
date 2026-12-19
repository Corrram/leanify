import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Special linear generators and skew adjoints.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpecialLinearGenerators/article.tex --lean tests/GapSpecialLinearGenerators/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSpecialLinearGenerators.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSpecialLinearGenerators "article.tex" "fnv1a64:bb92408e2ea402c8" with GapSpecialLinearGenerators.vocabulary
