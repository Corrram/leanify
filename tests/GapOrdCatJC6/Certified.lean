import GapOrdCatJC6.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdCatJC6.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdCatJC6 "article.tex" using GapOrdCatJC6.Proofs
