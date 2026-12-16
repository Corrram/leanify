import GapDigraphJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDigraphJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDigraphJC1 "article.tex" using GapDigraphJC1.Proofs
