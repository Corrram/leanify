import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the block that is read first (`\begin{leanifynotions}` … `\end{leanifynotions}`): the notions of an appendix are used in a lemma before it. The kernel audit of this article covers the order of the blocks. After editing the article, run

    lake exe leanify prepare tests/NotionsFirst/article.tex --lean tests/NotionsFirst/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def NotionsFirst.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article NotionsFirst "article.tex" "fnv1a64:9d39a4c657a7a649" with NotionsFirst.vocabulary
