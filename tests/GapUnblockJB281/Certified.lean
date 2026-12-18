import GapUnblockJB281.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB281.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB281 "article.tex" using GapUnblockJB281.Proofs
