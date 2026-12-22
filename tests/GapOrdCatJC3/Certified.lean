import GapOrdCatJC3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdCatJC3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdCatJC3 "article.tex" using GapOrdCatJC3.Proofs
