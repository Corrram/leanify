import GapUnblockJB994.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB994.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB994 "article.tex" using GapUnblockJB994.Proofs
