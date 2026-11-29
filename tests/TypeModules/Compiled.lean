import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`, continued: modules and vector spaces over a ring or a field that the article binds, with scalar multiples, linear maps, subspaces, spans, bases and the dimension. After editing the article, run

    lake exe leanify prepare tests/TypeModules/article.tex --lean tests/TypeModules/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeModules.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeModules "article.tex" "fnv1a64:e55ac8537e20c380" with TypeModules.vocabulary
