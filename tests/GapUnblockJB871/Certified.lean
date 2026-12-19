import GapUnblockJB871.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB871.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB871 "article.tex" using GapUnblockJB871.Proofs
