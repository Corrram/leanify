import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): relations of elements of an ordered set (covering, atoms, limits), of a
monoid (regular, relatively prime), of points of a space (specialization), antichains, maps with
dense range, uniform embeddings and the thickenings of a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelations/article.tex --lean tests/GapRelations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelations "article.tex" "fnv1a64:81bdbb9c3e1726db" with GapRelations.vocabulary
