import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A type bound with two nouns over two other types (a module over a ring that is a Lie ring module over a Lie algebra, an algebra with a group acting on it) and the relations of the three types: Lie modules, Galois groups of ring extensions, towers of brackets; nouns of types with `with` or a Greek letter before `over`.
Regenerate the pin with

    lake exe leanify prepare tests/GapTwoOver/article.tex --lean tests/GapTwoOver/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTwoOver.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTwoOver "article.tex" "fnv1a64:0794249d46274234" with GapTwoOver.vocabulary
