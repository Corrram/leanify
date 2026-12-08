import GapMoreBinders2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapMoreBinders2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapMoreBinders2 "article.tex" using GapMoreBinders2.Proofs
