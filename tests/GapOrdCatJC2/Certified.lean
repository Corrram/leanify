import GapOrdCatJC2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOrdCatJC2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOrdCatJC2 "article.tex" using GapOrdCatJC2.Proofs
