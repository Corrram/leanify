import GapUnblockJB753.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB753.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB753 "article.tex" using GapUnblockJB753.Proofs
