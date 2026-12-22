import GapUnblockJB963.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB963.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB963 "article.tex" using GapUnblockJB963.Proofs
