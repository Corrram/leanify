import GapUnblockJB230.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB230.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB230 "article.tex" using GapUnblockJB230.Proofs
