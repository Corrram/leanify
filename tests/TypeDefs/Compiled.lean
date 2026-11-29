import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the field `types`, continued: definitions of the article about a type that it binds (a notion of the elements of a group, a function of them, a notion of a type itself, of its subsets, of maps between two types), read at every type with the same structures. After editing the article, run

    lake exe leanify prepare tests/TypeDefs/article.tex --lean tests/TypeDefs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeDefs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeDefs "article.tex" "fnv1a64:89fc648dad470617" with TypeDefs.vocabulary
