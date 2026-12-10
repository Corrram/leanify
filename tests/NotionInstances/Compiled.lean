import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the notions that an article defines, used at concrete instances: the variables of
the result of a definition (`n` of `$\mathbb{R}^n$`, the metric space `X`) are read from the
object that the word is said of, a ratio that a definition asks to exist (`there is a real
number $r$ with $0<r<1$ such that …`), a formula and a clause with its binders in a
condition, and subsets of `$\mathbb{R}^n$` with the field `vectors`. After editing the
article, run

    lake exe leanify prepare tests/NotionInstances/article.tex --lean tests/NotionInstances/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `vectors`, `realsets` and
`structures`. -/
def NotionInstances.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["vectors", "realsets", "structures"]

#leanify_article NotionInstances "article.tex" "fnv1a64:c9322231b7b53441" with NotionInstances.vocabulary
