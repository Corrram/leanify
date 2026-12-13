import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the domains of the trace and the determinant of a linear map, and of the norm and the
trace of an element of an algebra: each is defined only where the module is free and finitely
generated, and a claim that uses one asks for it. After editing the article, run

    lake exe leanify prepare tests/TraceDomain/article.tex --lean tests/TraceDomain/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TraceDomain.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TraceDomain "article.tex" "fnv1a64:1346d4ede6ab5a40" with TraceDomain.vocabulary
