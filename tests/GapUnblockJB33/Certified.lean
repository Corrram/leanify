import GapUnblockJB33.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB33.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB33 "article.tex" using GapUnblockJB33.Proofs
