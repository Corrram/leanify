import GapOrdFunJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdFunJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdFunJC2 "article.tex" using GapOrdFunJC2.Proofs
