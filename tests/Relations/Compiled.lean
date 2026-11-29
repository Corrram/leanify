import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the notions of two objects that an article defines (`a strict divisor of $n$`,
`close to $y$`), with the core alone. `Relations.doc` is the compilation of
`Relations.source`, the contents of `article.tex` (`leanify audit` has the kernel evaluate
it). The last string pins those contents: after editing the article, run

    lake exe leanify prepare tests/Relations/article.tex --lean tests/Relations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core. -/
def Relations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select []

#leanify_article Relations "article.tex" "fnv1a64:c04f5e3209f84c48" with Relations.vocabulary
