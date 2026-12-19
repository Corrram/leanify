import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The identity of parameterized transformations.
Regenerate the pin with

    lake exe leanify prepare tests/GapFunctorHomIdentityValues/article.tex --lean tests/GapFunctorHomIdentityValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFunctorHomIdentityValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFunctorHomIdentityValues "article.tex" "fnv1a64:8c89755c92c2cf4e" with GapFunctorHomIdentityValues.vocabulary
