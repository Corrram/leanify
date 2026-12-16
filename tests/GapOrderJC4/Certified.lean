import GapOrderJC4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrderJC4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrderJC4 "article.tex" using GapOrderJC4.Proofs
