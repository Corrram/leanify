import GapOrderJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderJC1 "article.tex" using GapOrderJC1.Proofs
