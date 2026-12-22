import GapOrderJC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderJC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderJC3 "article.tex" using GapOrderJC3.Proofs
