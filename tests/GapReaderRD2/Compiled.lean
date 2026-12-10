import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the reader (batch RD, 2): a notion whose arguments are joined by `and` as the object of a
comparison, before `and` and the next clause.
Regenerate the pin with

    lake exe leanify prepare tests/GapReaderRD2/article.tex --lean tests/GapReaderRD2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReaderRD2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReaderRD2 "article.tex" "fnv1a64:4ff32e91266c9d95" with GapReaderRD2.vocabulary
