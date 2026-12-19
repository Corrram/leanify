import GapUnblockJB527.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB527.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB527 "article.tex" using GapUnblockJB527.Proofs
