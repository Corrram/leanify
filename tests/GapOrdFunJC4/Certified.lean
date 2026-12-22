import GapOrdFunJC4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdFunJC4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdFunJC4 "article.tex" using GapOrdFunJC4.Proofs
