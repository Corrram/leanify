import GapOrdFunJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdFunJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdFunJC1 "article.tex" using GapOrdFunJC1.Proofs
