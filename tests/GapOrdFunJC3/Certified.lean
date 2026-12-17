import GapOrdFunJC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdFunJC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdFunJC3 "article.tex" using GapOrdFunJC3.Proofs
