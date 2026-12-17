import GapOrdCatJC5.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdCatJC5.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdCatJC5 "article.tex" using GapOrdCatJC5.Proofs
