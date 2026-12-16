import GapIncidJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIncidJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIncidJC1 "article.tex" using GapIncidJC1.Proofs
