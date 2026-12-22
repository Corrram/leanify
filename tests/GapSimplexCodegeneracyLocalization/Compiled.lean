import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of a codegeneracy in the localized simplex category.
Regenerate the pin with

    lake exe leanify prepare tests/GapSimplexCodegeneracyLocalization/article.tex --lean tests/GapSimplexCodegeneracyLocalization/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSimplexCodegeneracyLocalization.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSimplexCodegeneracyLocalization "article.tex" "fnv1a64:17fd752abce7f7b1" with GapSimplexCodegeneracyLocalization.vocabulary
