import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`: quotients of a group by a normal subgroup and of a ring by an ideal, the separation axioms by their letters, and the closure as a bar. After editing `article.tex`, run

    lake exe leanify prepare tests/TypeQuotients/article.tex --lean tests/TypeQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeQuotients "article.tex" "fnv1a64:826d1eb6592c78e7" with TypeQuotients.vocabulary
