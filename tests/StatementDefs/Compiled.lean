import Leanify.Meta

/-! # `article.tex`, compiled

A test of definitions inside the statement of a result: `Here $T$ denotes …` and `Here
$m\coloneqq e$` after the claim that uses them (read before it), `Let $m$ denote $e$`, `Let
$h$ denote the harmonic mean $e$ of …`, `Let $x$ denote a real number`, `Setting
$y\coloneqq e$, we have …`, and names given to objects (`, which we call the \emph{lift} of
$x$`, `; we refer to $y$ as …`), which are not read; and `Then the number $y\coloneqq e$ is positive.`, a definition
inside a claim. Regenerate the pin with

    lake exe leanify prepare tests/StatementDefs/article.tex --lean tests/StatementDefs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_article StatementDefs "article.tex" "fnv1a64:f14f95b2168709b7"
