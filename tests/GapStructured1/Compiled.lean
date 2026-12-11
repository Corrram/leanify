import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects with a structure in a monoidal category, bicategories, categories acted on, graded families of subobjects, products of a family of subsets, sets of pairs as relations.
Regenerate the pin with

    lake exe leanify prepare tests/GapStructured1/article.tex --lean tests/GapStructured1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStructured1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStructured1 "article.tex" "fnv1a64:e94f4473c430097a" with GapStructured1.vocabulary
