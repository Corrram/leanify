import Leanify.Meta

/-! # `article.tex`, compiled

A test of three endings of sentences: big O, o and asymptotic equivalence as a variable
tends to a point (`$a_n=O(1/n)$ as $n\to\infty$`, `\qquad\text{as }n\to\infty` in a display,
`$b_n\sim\frac{n^2}{2}$` alone), a constant `depending on $p$` without `only`, and a
quantifier with `with` inside `such that`. After editing the article, run

    lake exe leanify prepare tests/LimitsConstants/article.tex --lean tests/LimitsConstants/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article LimitsConstants "article.tex" "fnv1a64:94f6dc1133fb1721"
