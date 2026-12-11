import GapGraphs3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphs3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphs3 "article.tex" using GapGraphs3.Proofs
