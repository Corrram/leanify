import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the standing context: sentences of the running text that bind letters, one about a letter of another, stated in every result that uses them. The kernel audit of this article covers that step. After editing the article, run

    lake exe leanify prepare tests/StandingContext/article.tex --lean tests/StandingContext/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def StandingContext.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article StandingContext "article.tex" "fnv1a64:b29a478a57b04e91" with StandingContext.vocabulary
