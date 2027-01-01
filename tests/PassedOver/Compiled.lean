import Leanify.Meta

/-! # `article.tex`, compiled

A test of the words that a reading passes over: words before `that is`, reasons in words, the
digits after `\approx`, conditions in a heading, in a tag and in a note. The kernel checks which
sentences have such words. After editing the article, run

    lake exe leanify prepare tests/PassedOver/article.tex --lean tests/PassedOver/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article PassedOver "article.tex" "fnv1a64:41fa3c1f850b0085"
