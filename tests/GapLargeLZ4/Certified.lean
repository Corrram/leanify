import GapLargeLZ4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLargeLZ4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLargeLZ4 "article.tex" using GapLargeLZ4.Proofs
