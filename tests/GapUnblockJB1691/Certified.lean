import GapUnblockJB1691.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB1691.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB1691 "article.tex" using GapUnblockJB1691.Proofs
