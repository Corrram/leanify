import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

`StatementShapes.doc` is the compilation of `StatementShapes.source`, the contents of `article.tex`, by
`compileArticle StatementShapes.vocab` (`leanify audit` has the kernel evaluate it). The last
string pins those contents: after editing the article, run

    lake exe leanify prepare tests/StatementShapes/article.tex --lean tests/StatementShapes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `realfunctions` and `series`. -/
def StatementShapes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["realfunctions", "series"]

#leanify_article StatementShapes "article.tex" "fnv1a64:2a89df72580cf490" with StatementShapes.vocabulary
