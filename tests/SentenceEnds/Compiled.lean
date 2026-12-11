import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

`SentenceEnds.doc` is the compilation of `SentenceEnds.source`, the contents of `article.tex`, by
`compileArticle SentenceEnds.vocab` (`leanify audit` has the kernel evaluate it). The last
string pins those contents: after editing the article, run

    lake exe leanify prepare tests/SentenceEnds/article.tex --lean tests/SentenceEnds\Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields arithmetic, numbers, realfunctions. -/
def SentenceEnds.vocabulary : Leanify.Vocab := Leanify.Fields.select ["arithmetic", "numbers", "realfunctions"]

#leanify_article SentenceEnds "article.tex" "fnv1a64:1d62f5e86dfc8935" with SentenceEnds.vocabulary
