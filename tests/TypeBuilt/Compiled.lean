import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: the structures that a built type has from its types: a subgroup is a group, a product of groups a group, a structure named with its symbols. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeBuilt/article.tex --lean tests/TypeBuilt/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeBuilt.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeBuilt "article.tex" "fnv1a64:67d83343ad236370" with TypeBuilt.vocabulary
