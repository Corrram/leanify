import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the reader (batch RD): sentences that the agents adding vocabulary found it could not read:
several letters with one signature before a plural noun, an adjective with an object after `with`, a
list of hypotheses before `, then`, and a notion with `modulo` as an object.
Regenerate the pin with

    lake exe leanify prepare tests/GapReaderRD1/article.tex --lean tests/GapReaderRD1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReaderRD1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReaderRD1 "article.tex" "fnv1a64:cd8266facbdf6243" with GapReaderRD1.vocabulary
