import GapUnblockJB573.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB573.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB573 "article.tex" using GapUnblockJB573.Proofs
