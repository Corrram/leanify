import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of the sequences of elements of a type that a sentence binds (the field `types`): `Let $(x_n)$ be a sequence in $X$`, a function of the natural numbers; `$(x_n)$ converges to $a$`, `$x_n\to a$`, `$\lim_{n\to\infty}x_n=a$`, `convergent`, `Cauchy`, `bounded`, `has a convergent subsequence`, `a limit of $(x_n)$`, in metric, topological and normed spaces. After a change of the article, update the pin:

    lake exe leanify prepare tests/TypeSeqs/article.tex --lean tests/TypeSeqs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def TypeSeqs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article TypeSeqs "article.tex" "fnv1a64:3715bef8512cfe85" with TypeSeqs.vocabulary
