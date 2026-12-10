import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the reader (batch RE, 1): an equation or a composite of morphisms whose ends do not fit
(refused), a natural transformation named only under a subscript, and a notion as the object of a
comparison or of `lies in` before `and` and the next clause.
Regenerate the pin with

    lake exe leanify prepare tests/GapReaderRE1/article.tex --lean tests/GapReaderRE1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReaderRE1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReaderRE1 "article.tex" "fnv1a64:4680fec1cc02006d" with GapReaderRE1.vocabulary
