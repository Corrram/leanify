import GapUnblockJB57.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB57.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB57 "article.tex" using GapUnblockJB57.Proofs
