import GapMTreeRootPathValue.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMTreeRootPathValue.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMTreeRootPathValue "article.tex" using GapMTreeRootPathValue.Proofs
